-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p14
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:38:16.417225+00:00
-- url     : https://prove2.me/submissions/1bb08b53-9cb4-4b2d-837f-118410971e10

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

namespace HlawkaExplicitHighZeroBox10101000Ray1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(607/7920:ℚ), (911/1980:ℚ), (1223/2640:ℚ), (0:ℚ)],![(1223/2640:ℚ), (911/1980:ℚ), (607/7920:ℚ)]⟩,
  ⟨![(607/8000:ℚ), (911/2000:ℚ), (3669/8000:ℚ), (1/100:ℚ)],![(3836451009/8388608000:ℚ), (3833388159/8388608000:ℚ), (11230763/131072000:ℚ)]⟩,
  ⟨![(607/7920:ℚ), (223/495:ℚ), (749/1584:ℚ), (0:ℚ)],![(749/1584:ℚ), (223/495:ℚ), (607/7920:ℚ)]⟩,
  ⟨![(607/8000:ℚ), (223/500:ℚ), (749/1600:ℚ), (1/100:ℚ)],![(783258211/1677721600:ℚ), (3753548233/8388608000:ℚ), (89846089/1048576000:ℚ)]⟩,
  ⟨![(59/880:ℚ), (911/1980:ℚ), (749/1584:ℚ), (0:ℚ)],![(749/1584:ℚ), (911/1980:ℚ), (59/880:ℚ)]⟩,
  ⟨![(531/8000:ℚ), (911/2000:ℚ), (749/1600:ℚ), (1/100:ℚ)],![(391578927/838860800:ℚ), (3833614649/8388608000:ℚ), (639204081/8388608000:ℚ)]⟩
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

private def pw1 := cornerPower qLo qHi (30445971/33554432:ℚ) (8572012281354,8572012281365) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (36662893/33554432:ℚ) (11507589151304,11507589151318) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw4 := cornerPower qLo qHi (7586343/16777216:ℚ) (2842388010212,2842388010239) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (15974951/16777216:ℚ) (9252762726608,9252762726616) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (17579481/16777216:ℚ) (10768439991893,10768439991901) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (348057/524288:ℚ) (5224012325567,5224012325592) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (438375/524288:ℚ) (7530263176804,7530263176822) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (610201/524288:ℚ) (12719023788482,12719023788505) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw7,pw8,pw9]⟩

private def pw10 := cornerPower qLo qHi (7247793/33554432:ℚ) (881327948215,881327948232) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (24025009/33554432:ℚ) (5889027786962,5889027786986) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (26306639/33554432:ℚ) (6799766328856,6799766328876) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw11]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def pw16 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def pw17 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw18 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.1)

private def shift_0000 : Fin 3 → ℚ := ![(709145/8388608:ℚ), (1317691/16777216:ℚ), (-6393817/8388608:ℚ)]

private def mixed_0000 : ℚ := (122715/2097152:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 1 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half false false

private def box_000100 : RayRectangle := box_00010.half true false

private def pw19 := cornerPower qLo qHi (7755743/33554432:ℚ) (981213195941,981213195960) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (32921567/33554432:ℚ) (9702716054650,9702716054655) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (34187297/33554432:ℚ) (10300582145080,10300582145085) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw19,pw20,pw21,pw19]⟩

private def pw22 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw23 := cornerPower qLo qHi (5509261/16777216:ℚ) (1711867143034,1711867143057) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (13897869/16777216:ℚ) (7419847000811,7419847000828) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (15462259/16777216:ℚ) (8786540391822,8786540391832) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (9703565/16777216:ℚ) (4198692052214,4198692052242) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw22,pw3,![pw23,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (1908687/16777216:ℚ) (319020717788,319020717799) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (14491599/16777216:ℚ) (7928493935442,7928493935458) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (14868529/16777216:ℚ) (8257825827535,8257825827548) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (6102991/16777216:ℚ) (2013356402203,2013356402228) (by decide +kernel)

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

private def pw34 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def pw35 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def pw36 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def pw37 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_000100 : Fin 3 → ℚ := ![(235865/2097152:ℚ), (278215/2097152:ℚ), (-2359459/4194304:ℚ)]

private def mixed_000100 : ℚ := (215795/1048576:ℚ)

private def form_000100 : CornerBilinear := cornerBilinearOf 1 shift_000100 mixed_000100

private theorem check_000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100) (cross:=mixed_000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100) (ps:=profiles) box_000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw35,pw36,pw37] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_000101 : RayRectangle := box_00010.half true true

private def box_0001010 : RayRectangle := box_000101.half true false

private def box_00010100 : RayRectangle := box_0001010.half false false

private def box_000101000 : RayRectangle := box_00010100.half false false

private def box_0001010000 : RayRectangle := box_000101000.half true false

private def pw38 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw39 := cornerPower qLo qHi (5949055/33554432:ℚ) (644487724561,644487724575) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (33212031/33554432:ℚ) (9838748353528,9838748353532) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (33896833/33554432:ℚ) (10162217073593,10162217073597) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw38,![pw39,pw40,pw41,pw39]⟩

private def pw42 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw43 := cornerPower qLo qHi (6832749/33554432:ℚ) (802686862974,802686862991) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (31998573/33554432:ℚ) (9275113089199,9275113089207) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (33013139/33554432:ℚ) (9745526283787,9745526283792) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (8929901/33554432:ℚ) (1226873854030,1226873854050) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw42,pw13,![pw43,pw44,pw45,pw46]⟩

private def pw47 := cornerPower qLo qHi (5038019/33554432:ℚ) (495221038697,495221038710) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (32300995/33554432:ℚ) (9414434629412,9414434629419) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (32710717/33554432:ℚ) (9604407706192,9604407706198) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (7135171/33554432:ℚ) (859721100127,859721100145) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw42,pw38,![pw47,pw48,pw49,pw50]⟩

private def pw51 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw15.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw52 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-3/16:ℚ) pw52.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw52 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw53 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.1)

private def pw54 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_0001010000 : Fin 3 → ℚ := ![(86707/524288:ℚ), (3303615/16777216:ℚ), (-1107/2048:ℚ)]

private def mixed_0001010000 : ℚ := (5979/32768:ℚ)

private def form_0001010000 : CornerBilinear := cornerBilinearOf 1 shift_0001010000 mixed_0001010000

private theorem check_0001010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001010000) (cross:=mixed_0001010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001010000) (ps:=profiles) box_0001010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt7 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw35,pw53,pw54] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_0001010001 : RayRectangle := box_000101000.half true true

private def box_00010100010 : RayRectangle := box_0001010001.half false false

private def box_000101000100 : RayRectangle := box_00010100010.half false false

private theorem check_000101000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101000100 :=
  adaptiveCornerCheck_omitted (r:=box_000101000100) (main:=1) ![⟨(9876458053070,9876458053074),
    (10000000000000,10000000000000),
    (9908301040253,9908301040258)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩,⟨(569926980189,569926980203),
    (3936112789734,3936112789804),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000101000101 : RayRectangle := box_00010100010.half false true

private def pw55 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (5720735/33554432:ℚ) (605726234648,605726234663) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (32983711/33554432:ℚ) (9731761006692,9731761006697) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (33600865/33554432:ℚ) (10021941764554,10021941764557) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (6245023/33554432:ℚ) (696041703514,696041703529) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw55,pw38,![pw56,pw57,pw58,pw59]⟩

private def pw60 := cornerPower qLo qHi (1975847/16777216:ℚ) (336994489876,336994489886) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (16655911/16777216:ℚ) (9885644387944,9885644387947) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (16636377/16777216:ℚ) (9867274870611,9867274870615) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (2237991/16777216:ℚ) (410560566266,410560566278) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw55,pw31,![pw60,pw61,pw62,pw63]⟩

private def pw64 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (5492773/33554432:ℚ) (567918036921,567918036935) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (32755749/33554432:ℚ) (9625372739263,9625372739268) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (33304539/33554432:ℚ) (9882219012933,9882219012937) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (6541349/33554432:ℚ) (749110272541,749110272557) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw64,pw38,![pw65,pw66,pw67,pw68]⟩

private def pw69 := cornerPower qLo qHi (466053/4194304:ℚ) (307319272851,307319272862) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (4136069/4194304:ℚ) (9780834327883,9780834327887) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (4121467/4194304:ℚ) (9726161621937,9726161621942) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (597125/4194304:ℚ) (455175864722,455175864735) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw64,pw31,![pw69,pw70,pw71,pw72]⟩

private def pw73 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.1)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-63/64:ℚ) (-31/32:ℚ) pw16.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-63/64:ℚ):ℝ) ((-31/32:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw74 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap6Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-1/8:ℚ) pw74.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw74 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw75 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_000101000101 : Fin 3 → ℚ := ![(24129/131072:ℚ), (1858005/8388608:ℚ), (-424869/1048576:ℚ)]

private def mixed_000101000101 : ℚ := (1173/4096:ℚ)

private def form_000101000101 : CornerBilinear := cornerBilinearOf 1 shift_000101000101 mixed_000101000101

private theorem check_000101000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101000101) (cross:=mixed_000101000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101000101) (ps:=profiles) box_000101000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt11 pt12 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw35,pw53,pw75] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_00010100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100010 :=
  adaptiveCornerCheck_split box_00010100010 false check_000101000100 check_000101000101

private def box_00010100011 : RayRectangle := box_0001010001.half false true

private def pw76 := cornerPower qLo qHi (3284077/33554432:ℚ) (251327146970,251327146979) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (32644205/33554432:ℚ) (9573473349277,9573473349283) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (32367507/33554432:ℚ) (9445178514363,9445178514369) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (5381229/33554432:ℚ) (549747629128,549747629142) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw42,pw31,![pw76,pw77,pw78,pw79]⟩

private def pw80 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.1)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw15.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010100011 : Fin 3 → ℚ := ![(100755/524288:ℚ), (3847419/16777216:ℚ), (-98289/262144:ℚ)]

private def mixed_00010100011 : ℚ := (10407/32768:ℚ)

private def form_00010100011 : CornerBilinear := cornerBilinearOf 1 shift_00010100011 mixed_00010100011

private theorem check_00010100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010100011) (cross:=mixed_00010100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010100011) (ps:=profiles) box_00010100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt13 pt9 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw35,pw35,pw75] (by decide +kernel) (gx:=gap7Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_0001010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010001 :=
  adaptiveCornerCheck_split box_0001010001 false check_00010100010 check_00010100011

private theorem check_000101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101000 :=
  adaptiveCornerCheck_split box_000101000 true check_0001010000 check_0001010001

private def box_000101001 : RayRectangle := box_00010100.half false true

private def pw81 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw82 := cornerPower qLo qHi (2956931/16777216:ℚ) (638455336872,638455336886) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (15539843/16777216:ℚ) (8856520171610,8856520171621) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (15917437/16777216:ℚ) (9200019502970,9200019502978) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (5054083/16777216:ℚ) (1493178270017,1493178270039) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw81,pw13,![pw82,pw83,pw84,pw85]⟩

private def pw86 := cornerPower qLo qHi (2406377/33554432:ℚ) (153529115959,153529115967) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (31766505/33554432:ℚ) (9168723356274,9168723356282) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (31148055/33554432:ℚ) (8887419138783,8887419138793) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (6600681/33554432:ℚ) (759908080156,759908080172) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw81,pw31,![pw86,pw87,pw88,pw89]⟩

private def pw90 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap8Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw90.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw90 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw91 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def gap9Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw74.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw74 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw92 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def shift_000101001 : Fin 3 → ℚ := ![(212063/1048576:ℚ), (1982463/8388608:ℚ), (-833715/2097152:ℚ)]

private def mixed_000101001 : ℚ := (41187/131072:ℚ)

private def form_000101001 : CornerBilinear := cornerBilinearOf 1 shift_000101001 mixed_000101001

private theorem check_000101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101001) (cross:=mixed_000101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101001) (ps:=profiles) box_000101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt14 pt15 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw75,pw35,pw35,pw92] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_00010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100 :=
  adaptiveCornerCheck_split box_00010100 false check_000101000 check_000101001

private def box_00010101 : RayRectangle := box_0001010.half false true

private def pw93 := cornerPower qLo qHi (67391/4194304:ℚ) (14337893158,14337893162) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (3737407/4194304:ℚ) (8329328778705,8329328778719) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (3602625/4194304:ℚ) (7858284272143,7858284272159) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (1115967/4194304:ℚ) (1226402443411,1226402443431) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw22,pw31,![pw93,pw94,pw95,pw96]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw32.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw97 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_00010101 : Fin 3 → ℚ := ![(229571/1048576:ℚ), (2105019/8388608:ℚ), (48585/524288:ℚ)]

private def mixed_00010101 : ℚ := (229239/262144:ℚ)

private def form_00010101 : CornerBilinear := cornerBilinearOf 1 shift_00010101 mixed_00010101

private theorem check_00010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010101) (cross:=mixed_00010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010101) (ps:=profiles) box_00010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt16 pt6 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw16,pw16,pw97] (by decide +kernel) (gx:=gap10Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_0001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010 :=
  adaptiveCornerCheck_split box_0001010 false check_00010100 check_00010101

private def box_0001011 : RayRectangle := box_000101.half true true

private def box_00010110 : RayRectangle := box_0001011.half false false

private def box_000101100 : RayRectangle := box_00010110.half true false

private def box_0001011000 : RayRectangle := box_000101100.half false false

private def box_00010110000 : RayRectangle := box_0001011000.half false false

private theorem check_00010110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110000 :=
  adaptiveCornerCheck_omitted (r:=box_00010110000) (main:=1) ![⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩,⟨(299723761657,299723761667),
    (3376097236044,3376097236114),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010110001 : RayRectangle := box_0001011000.half false true

private def box_000101100010 : RayRectangle := box_00010110001.half true false

private def pw98 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (HlawkaLower.criticalCornerPowers.2.2.2.1.1)

private def pw99 := cornerPower qLo qHi (2866353/33554432:ℚ) (202578812092,202578812100) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (33275057/33554432:ℚ) (9868357376328,9868357376332) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (32785231/33554432:ℚ) (9639107473290,9639107473295) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (3914929/33554432:ℚ) (332038754120,332038754131) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw64,pw98,![pw99,pw100,pw101,pw102]⟩

private def pw103 := cornerPower qLo qHi (2430321/33554432:ℚ) (155957420322,155957420329) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (32839025/33554432:ℚ) (9664187022542,9664187022547) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (32172687/33554432:ℚ) (9355231327268,9355231327275) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (4527473/33554432:ℚ) (418071530806,418071530818) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw42,pw98,![pw103,pw104,pw105,pw106]⟩

private def pw107 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (HlawkaLower.criticalCornerPowers.2.1.2.1)

private def gap11Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-3/32:ℚ) pw107.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-3/32:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw107 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000101100010 : Fin 3 → ℚ := ![(113201/524288:ℚ), (4313659/16777216:ℚ), (-40009/262144:ℚ)]

private def mixed_000101100010 : ℚ := (8315/16384:ℚ)

private def form_000101100010 : CornerBilinear := cornerBilinearOf 1 shift_000101100010 mixed_000101100010

private theorem check_000101100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101100010) (cross:=mixed_000101100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101100010) (ps:=profiles) box_000101100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt18 pt14 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw74,pw35,pw35,pw52] (by decide +kernel) (gx:=gap7Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_000101100011 : RayRectangle := box_00010110001.half true true

private def pw108 := cornerPower qLo qHi (2024265/33554432:ℚ) (116725549427,116725549433) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (33481545/33554432:ℚ) (9965593294923,9965593294926) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (32578743/33554432:ℚ) (9543063320543,9543063320549) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (3072841/33554432:ℚ) (226191559441,226191559450) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw64,pw91,![pw108,pw109,pw110,pw111]⟩

private def pw112 := cornerPower qLo qHi (400229/8388608:ℚ) (80474839027,80474839032) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (8264549/8388608:ℚ) (9766616111720,9766616111724) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (7988379/8388608:ℚ) (9254421638813,9254421638821) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (924517/8388608:ℚ) (303362952589,303362952599) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw42,pw91,![pw112,pw113,pw114,pw115]⟩

private def pw116 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.1)

private def gap12Cap : ℚ := cornerBlendUpper qHi (-3/32:ℚ) (-1/16:ℚ) pw116.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-3/32:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw116 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw117 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def shift_000101100011 : Fin 3 → ℚ := ![(126305/524288:ℚ), (597479/2097152:ℚ), (75373/524288:ℚ)]

private def mixed_000101100011 : ℚ := (12683/16384:ℚ)

private def form_000101100011 : CornerBilinear := cornerBilinearOf 1 shift_000101100011 mixed_000101100011

private theorem check_000101100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101100011) (cross:=mixed_000101100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101100011) (ps:=profiles) box_000101100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt20 pt19 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw35,pw35,pw117] (by decide +kernel) (gx:=gap7Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_00010110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110001 :=
  adaptiveCornerCheck_split box_00010110001 true check_000101100010 check_000101100011

private theorem check_0001011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011000 :=
  adaptiveCornerCheck_split box_0001011000 false check_00010110000 check_00010110001

private def box_0001011001 : RayRectangle := box_000101100.half false true

private def pw118 := cornerPower qLo qHi (785803/33554432:ℚ) (26050721064,26050721068) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (32243083/33554432:ℚ) (9387696067561,9387696067568) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (30671477/33554432:ℚ) (8672860655279,8672860655290) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (4980107/33554432:ℚ) (486228922446,486228922459) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw81,pw91,![pw118,pw119,pw120,pw121]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw116.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw116 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001011001 : Fin 3 → ℚ := ![(148025/524288:ℚ), (5407081/16777216:ℚ), (76055/262144:ℚ)]

private def mixed_0001011001 : ℚ := (62587/65536:ℚ)

private def form_0001011001 : CornerBilinear := cornerBilinearOf 1 shift_0001011001 mixed_0001011001

private theorem check_0001011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001011001) (cross:=mixed_0001011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001011001) (ps:=profiles) box_0001011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt21 pt16 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw74,pw35,pw16,pw75] (by decide +kernel) (gx:=gap8Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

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

private def pw122 := cornerPower qLo qHi (811997/33554432:ℚ) (27440422323,27440422327) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (33317853/33554432:ℚ) (9888481248000,9888481248004) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (31693859/33554432:ℚ) (9135512547153,9135512547162) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (2909149/33554432:ℚ) (207393576271,207393576279) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw42,pw51,![pw122,pw123,pw124,pw125]⟩

private def pw126 := cornerPower qLo qHi (24771/8388608:ℚ) (978243297,978243300) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (8151235/8388608:ℚ) (9555228713757,9555228713763) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (7577405/8388608:ℚ) (8511246276966,8511246276979) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (1073347/8388608:ℚ) (384333398030,384333398041) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw81,pw51,![pw126,pw127,pw128,pw129]⟩

private def pw130 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.1)

private def gap14Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw130.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw130 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010110110 : Fin 3 → ℚ := ![(437863/1048576:ℚ), (7639599/16777216:ℚ), (1268369/524288:ℚ)]

private def mixed_00010110110 : ℚ := (12775/4096:ℚ)

private def form_00010110110 : CornerBilinear := cornerBilinearOf 1 shift_00010110110 mixed_00010110110

private theorem check_00010110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010110110) (cross:=mixed_00010110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010110110) (ps:=profiles) box_00010110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt23 pt22 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw116,pw35,pw16,pw117] (by decide +kernel) (gx:=gap8Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_00010110111 : RayRectangle := box_0001011011.half true true

private def box_000101101110 : RayRectangle := box_00010110111.half false false

private def box_0001011011100 : RayRectangle := box_000101101110.half true false

private theorem check_0001011011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011011100 :=
  adaptiveCornerCheck_omitted (r:=box_0001011011100) (main:=1) ![⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(26083779124,26083779128),
    (1316872427980,1316872428031),
    (877914951986,877914952028)⟩,⟨(266507636803,266507636813),
    (2962962962958,2962962963027),
    (2250731490695,2250731490759)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001011011101 : RayRectangle := box_000101101110.half true true

private theorem check_0001011011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011011101 :=
  adaptiveCornerCheck_omitted (r:=box_0001011011101) (main:=1) ![⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4572473707,4572473710),
    (877914951986,877914952028),
    (0,0)⟩,⟨(204512365231,204512365239),
    (2740331535159,2740331535227),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000101101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101101110 :=
  adaptiveCornerCheck_split box_000101101110 true check_0001011011100 check_0001011011101

private def box_000101101111 : RayRectangle := box_00010110111.half false true

private def pw131 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (432593/33554432:ℚ) (10114473268,10114473271) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (32938449/33554432:ℚ) (9710603218049,9710603218054) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (31024687/33554432:ℚ) (8831692534806,8831692534817) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (3578321/33554432:ℚ) (287941696952,287941696962) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw131,pw51,![pw132,pw133,pw134,pw135]⟩

private def pw136 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw137 := cornerPower qLo qHi (97279/33554432:ℚ) (950149302,950149305) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (33457153/33554432:ℚ) (9954088695177,9954088695180) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (30505983/33554432:ℚ) (8598807683652,8598807683664) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (3048449/33554432:ℚ) (223352384693,223352384701) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw131,pw136,![pw137,pw138,pw139,pw140]⟩

private def pw141 := cornerPower qLo qHi (432739/33554432:ℚ) (10119884280,10119884283) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (33121693/33554432:ℚ) (9796365703707,9796365703711) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (29792867/33554432:ℚ) (8282402847034,8282402847048) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (3761565/33554432:ℚ) (311660128373,311660128384) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw81,pw136,![pw141,pw142,pw143,pw144]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw90.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw90 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap16Cap : ℚ := 4*(pw80.cert.values.hi)

private theorem gap16 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_uniform pw80 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_000101101111 : Fin 3 → ℚ := ![(47207/131072:ℚ), (6951597/16777216:ℚ), (-62163/524288:ℚ)]

private def mixed_000101101111 : ℚ := (-1951/16384:ℚ)

private def form_000101101111 : CornerBilinear := cornerBilinearOf 1 shift_000101101111 mixed_000101101111

private theorem check_000101101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101101111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101101111) (cross:=mixed_000101101111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101101111) (ps:=profiles) box_000101101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt26 pt24 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw130,pw35,pw15,pw117] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_00010110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110111 :=
  adaptiveCornerCheck_split box_00010110111 false check_000101101110 check_000101101111

private theorem check_0001011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011011 :=
  adaptiveCornerCheck_split box_0001011011 true check_00010110110 check_00010110111

private theorem check_000101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101101 :=
  adaptiveCornerCheck_split box_000101101 false check_0001011010 check_0001011011

private theorem check_00010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110 :=
  adaptiveCornerCheck_split box_00010110 true check_000101100 check_000101101

private def box_00010111 : RayRectangle := box_0001011.half false true

private def pw145 := cornerPower qLo qHi (1134349/16777216:ℚ) (139841587582,139841587589) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (15642867/16777216:ℚ) (8949762782216,8949762782225) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (13717261/16777216:ℚ) (7267601010980,7267601010998) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (3059955/16777216:ℚ) (674070025042,674070025057) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw22,pw136,![pw145,pw146,pw147,pw148]⟩

private def gap17Cap : ℚ := 4*(pw91.cert.values.hi)

private theorem gap17 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_uniform pw91 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00010111 : Fin 3 → ℚ := ![(261193/2097152:ℚ), (873191/4194304:ℚ), (-261467/1048576:ℚ)]

private def mixed_00010111 : ℚ := (15645/131072:ℚ)

private def form_00010111 : CornerBilinear := cornerBilinearOf 1 shift_00010111 mixed_00010111

private theorem check_00010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010111) (cross:=mixed_00010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010111) (ps:=profiles) box_00010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt27 pt17 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw35,pw15,pw54] (by decide +kernel) (gx:=gap10Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_0001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011 :=
  adaptiveCornerCheck_split box_0001011 false check_00010110 check_00010111

private theorem check_000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101 :=
  adaptiveCornerCheck_split box_000101 true check_0001010 check_0001011

private theorem check_00010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_split box_00010 true check_000100 check_000101

private def box_00011 : RayRectangle := box_0001.half false true

private def pw149 := cornerPower qLo qHi (6080005/33554432:ℚ) (667116956843,667116956858) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (27474427/33554432:ℚ) (7284362966002,7284362966021) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (22857221/33554432:ℚ) (5441827942809,5441827942834) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (10697211/33554432:ℚ) (1633423805086,1633423805109) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw3,pw136,![pw149,pw150,pw151,pw152]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap19Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap19 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw153 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw154 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def shift_00011 : Fin 3 → ℚ := ![(382997/4194304:ℚ), (3074597/16777216:ℚ), (-2510173/4194304:ℚ)]

private def mixed_00011 : ℚ := (-20289/1048576:ℚ)

private def form_00011 : CornerBilinear := cornerBilinearOf 1 shift_00011 mixed_00011

private theorem check_00011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011) (cross:=mixed_00011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011) (ps:=profiles) box_00011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt28 pt3 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw153,pw15,pw15,pw154] (by decide +kernel) (gx:=gap18Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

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

private def box_00100000010 : RayRectangle := box_0010000001.half true false

private theorem check_00100000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000010 :=
  adaptiveCornerCheck_omitted (r:=box_00100000010) (main:=1) ![⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(13717421123,13717421127),
    (0,0),
    (1316872427980,1316872428031)⟩,⟨(175838397709,175838397717),
    (2962962962958,2962962963027),
    (1316872427980,1316872428031)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100000011 : RayRectangle := box_0010000001.half true true

private theorem check_00100000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000011 :=
  adaptiveCornerCheck_omitted (r:=box_00100000011) (main:=1) ![⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(78251337374,78251337380),
    (2504042796019,2504042796085),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000001 :=
  adaptiveCornerCheck_split box_0010000001 true check_00100000010 check_00100000011

private theorem check_001000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000 :=
  adaptiveCornerCheck_split box_001000000 false check_0010000000 check_0010000001

private def box_001000001 : RayRectangle := box_00100000.half true true

private def box_0010000010 : RayRectangle := box_001000001.half false false

private def box_00100000100 : RayRectangle := box_0010000010.half false false

private theorem check_00100000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000100 :=
  adaptiveCornerCheck_omitted (r:=box_00100000100) (main:=1) ![⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(175838397709,175838397717),
    (1316872427980,1316872428031),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100000101 : RayRectangle := box_0010000010.half false true

private theorem check_00100000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000101 :=
  adaptiveCornerCheck_omitted (r:=box_00100000101) (main:=1) ![⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(78251337374,78251337380),
    (0,0),
    (2504042796019,2504042796085)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000010 :=
  adaptiveCornerCheck_split box_0010000010 false check_00100000100 check_00100000101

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

private def box_00100001000 : RayRectangle := box_0010000100.half true false

private def box_001000010000 : RayRectangle := box_00100001000.half false false

private def box_0010000100000 : RayRectangle := box_001000010000.half true false

private def pw155 := cornerPower qLo qHi (799949/33554432:ℚ) (26797915703,26797915707) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (33278771/33554432:ℚ) (9870103203019,9870103203023) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (29635789/33554432:ℚ) (8213298130159,8213298130173) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (3394355/33554432:ℚ) (264834153841,264834153851) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw81,pw80,![pw155,pw156,pw157,pw158]⟩

private def pw159 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (818339/33554432:ℚ) (27780886556,27780886560) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (32736093/33554432:ℚ) (9616219645312,9616219645317) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (29129891/33554432:ℚ) (7992190316058,7992190316073) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (4424541/33554432:ℚ) (403107196538,403107196550) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw159,pw136,![pw160,pw161,pw162,pw163]⟩

private def pw164 := cornerPower qLo qHi (302133/8388608:ℚ) (51537070239,51537070244) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (8217547/8388608:ℚ) (9678726668458,9678726668463) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (7248949/8388608:ℚ) (7933956797016,7933956797031) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (1008587/8388608:ℚ) (348234417262,348234417273) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw159,pw80,![pw164,pw165,pw166,pw167]⟩

private def pw168 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap20Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-27/32:ℚ) pw168.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-27/32:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw168 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap21Cap : ℚ := 4*(pw73.cert.values.hi)

private theorem gap21 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_uniform pw73 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw169 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_0010000100000 : Fin 3 → ℚ := ![(2167/8192:ℚ), (5547677/16777216:ℚ), (-374295/131072:ℚ)]

private def mixed_0010000100000 : ℚ := (-22983/8192:ℚ)

private def form_0010000100000 : CornerBilinear := cornerBilinearOf 1 shift_0010000100000 mixed_0010000100000

private theorem check_0010000100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000100000) (cross:=mixed_0010000100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000100000) (ps:=profiles) box_0010000100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt30 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw116,pw35,pw169,pw117] (by decide +kernel) (gx:=gap20Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_0010000100001 : RayRectangle := box_001000010000.half true true

private theorem check_0010000100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000100001 :=
  adaptiveCornerCheck_omitted (r:=box_0010000100001) (main:=1) ![⟨(7864698390614,7864698390629),
    (9248618931175,9248618931191),
    (9053944576526,9053944576545)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(26083779124,26083779128),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩,⟨(334358031722,334358031733),
    (3174304101681,3174304101751),
    (2504042796019,2504042796085)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001000010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000010000 :=
  adaptiveCornerCheck_split box_001000010000 true check_0010000100000 check_0010000100001

private def box_001000010001 : RayRectangle := box_00100001000.half false true

private def pw170 := cornerPower qLo qHi (1612121/33554432:ℚ) (81369399505,81369399510) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (32990887/33554432:ℚ) (9735116999130,9735116999135) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (28875097/33554432:ℚ) (7881675292009,7881675292025) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (3630759/33554432:ℚ) (294658213632,294658213642) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw159,pw51,![pw170,pw171,pw172,pw173]⟩

private def pw174 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw175 := cornerPower qLo qHi (614281/16777216:ℚ) (52897439806,52897439811) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (16162935/16777216:ℚ) (9425928286175,9425928286181) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (14245769/16777216:ℚ) (7716383020739,7716383020756) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (2531447/16777216:ℚ) (499102074576,499102074589) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw174,pw136,![pw175,pw176,pw177,pw178]⟩

private def pw179 := cornerPower qLo qHi (2047625/33554432:ℚ) (118867707149,118867707156) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (32555383/33554432:ℚ) (9532220201804,9532220201810) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (28262025/33554432:ℚ) (7618095454858,7618095454875) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (4243831/33554432:ℚ) (377325932536,377325932547) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw174,pw51,![pw179,pw180,pw181,pw182]⟩

private def pw183 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def gap22Cap : ℚ := cornerBlendUpper qHi (-27/32:ℚ) (-13/16:ℚ) pw183.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((-27/32:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw183 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap23Cap : ℚ := 4*(pw80.cert.values.hi)

private theorem gap23 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_uniform pw80 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_001000010001 : Fin 3 → ℚ := ![(114065/524288:ℚ), (610357/2097152:ℚ), (-952081/524288:ℚ)]

private def mixed_001000010001 : ℚ := (-25281/16384:ℚ)

private def form_001000010001 : CornerBilinear := cornerBilinearOf 1 shift_001000010001 mixed_001000010001

private theorem check_001000010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000010001) (cross:=mixed_001000010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000010001) (ps:=profiles) box_001000010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt33 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw116,pw35,pw90,pw117] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_00100001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001000 :=
  adaptiveCornerCheck_split box_00100001000 false check_001000010000 check_001000010001

private def box_00100001001 : RayRectangle := box_0010000100.half true true

private theorem check_00100001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001001 :=
  adaptiveCornerCheck_omitted (r:=box_00100001001) (main:=1) ![⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(299723761657,299723761667),
    (3376097236044,3376097236114),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000100 :=
  adaptiveCornerCheck_split box_0010000100 true check_00100001000 check_00100001001

private def box_0010000101 : RayRectangle := box_001000010.half false true

private def pw184 := cornerPower qLo qHi (2896437/33554432:ℚ) (205959056719,205959056728) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (32755147/33554432:ℚ) (9625092361755,9625092361761) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (28062261/33554432:ℚ) (7532926816276,7532926816293) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (3395019/33554432:ℚ) (264916270005,264916270014) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw174,pw91,![pw184,pw185,pw186,pw187]⟩

private def pw188 := cornerPower qLo qHi (238529/2097152:ℚ) (318900190808,318900190818) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (1989695/2097152:ℚ) (9200132181376,9200132181384) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (1680321/2097152:ℚ) (7038286276791,7038286276811) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (285759/2097152:ℚ) (424628289165,424628289178) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw22,pw91,![pw188,pw189,pw190,pw191]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw32.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap25Cap : ℚ := 4*(pw51.cert.values.hi)

private theorem gap25 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_uniform pw51 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000101 : Fin 3 → ℚ := ![(1055/131072:ℚ), (1013443/8388608:ℚ), (471059/524288:ℚ)]

private def mixed_0010000101 : ℚ := (120109/65536:ℚ)

private def form_0010000101 : CornerBilinear := cornerBilinearOf 1 shift_0010000101 mixed_0010000101

private theorem check_0010000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000101) (cross:=mixed_0010000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000101) (ps:=profiles) box_0010000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt36 pt28 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw74,pw35,pw90,pw52] (by decide +kernel) (gx:=gap24Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_001000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000010 :=
  adaptiveCornerCheck_split box_001000010 false check_0010000100 check_0010000101

private def box_001000011 : RayRectangle := box_00100001.half true true

private def box_0010000110 : RayRectangle := box_001000011.half false false

private theorem check_0010000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000110 :=
  adaptiveCornerCheck_omitted (r:=box_0010000110) (main:=1) ![⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010000111 : RayRectangle := box_001000011.half false true

private def pw192 := cornerPower qLo qHi (580895/4194304:ℚ) (435723520004,435723520016) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (4137697/4194304:ℚ) (9786936880202,9786936880207) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (3464479/4194304:ℚ) (7386067777172,7386067777190) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (205537/4194304:ℚ) (83958338930,83958338936) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw174,pw31,![pw192,pw193,pw194,pw195]⟩

private def pw196 := cornerPower qLo qHi (5597501/33554432:ℚ) (585175806198,585175806212) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (32151235/33554432:ℚ) (9345346495902,9345346495909) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (26569021/33554432:ℚ) (6907572841392,6907572841412) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (2791107/33554432:ℚ) (194214946822,194214946830) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw22,pw31,![pw196,pw197,pw198,pw199]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw116.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw116 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000111 : Fin 3 → ℚ := ![(158863/1048576:ℚ), (4065233/16777216:ℚ), (-1096229/1048576:ℚ)]

private def mixed_0010000111 : ℚ := (-15157/32768:ℚ)

private def form_0010000111 : CornerBilinear := cornerBilinearOf 1 shift_0010000111 mixed_0010000111

private theorem check_0010000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000111) (cross:=mixed_0010000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000111) (ps:=profiles) box_0010000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt38 pt37 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw35,pw168,pw117] (by decide +kernel) (gx:=gap24Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_001000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000011 :=
  adaptiveCornerCheck_split box_001000011 false check_0010000110 check_0010000111

private theorem check_00100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001 :=
  adaptiveCornerCheck_split box_00100001 true check_001000010 check_001000011

private theorem check_0010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000 :=
  adaptiveCornerCheck_split box_0010000 false check_00100000 check_00100001

private def box_0010001 : RayRectangle := box_001000.half true true

private def box_00100010 : RayRectangle := box_0010001.half false false

private def box_001000100 : RayRectangle := box_00100010.half false false

private def pw200 := cornerPower qLo qHi (2868795/33554432:ℚ) (202852425382,202852425391) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (34879941/33554432:ℚ) (10633306719746,10633306719754) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (32228923/33554432:ℚ) (9381162522160,9381162522167) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw0,pw31,![pw200,pw201,pw202,pw200]⟩

private def pw203 := cornerPower qLo qHi (798603/4194304:ℚ) (721615077224,721615077239) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (4444277/4194304:ℚ) (10960942080863,10960942080872) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (3944331/4194304:ℚ) (9071995293546,9071995293555) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw203,pw204,pw205,pw203]⟩

private def pw206 := cornerPower qLo qHi (1874703/16777216:ℚ) (310064915840,310064915851) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (16999665/16777216:ℚ) (10210963552471,10210963552476) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (15506191/16777216:ℚ) (8826141336314,8826141336324) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (826127/16777216:ℚ) (84603280959,84603280965) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw42,pw31,![pw206,pw207,pw208,pw209]⟩

private def pw210 := cornerPower qLo qHi (7319841/33554432:ℚ) (895254122305,895254122323) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (34623199/33554432:ℚ) (10509520709870,10509520709877) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (30388513/33554432:ℚ) (8546386176219,8546386176231) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (5222689/33554432:ℚ) (524298925674,524298925688) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw42,pw13,![pw210,pw211,pw212,pw213]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw74.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw74 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001000100 : Fin 3 → ℚ := ![(218371/1048576:ℚ), (2072585/8388608:ℚ), (-2229373/2097152:ℚ)]

private def mixed_001000100 : ℚ := (-25203/65536:ℚ)

private def form_001000100 : CornerBilinear := cornerBilinearOf 1 shift_001000100 mixed_001000100

private theorem check_001000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000100) (cross:=mixed_001000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000100) (ps:=profiles) box_001000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt41 pt42 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw75,pw36,pw16,pw75] (by decide +kernel) (gx:=gap3Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_001000101 : RayRectangle := box_00100010.half false true

private theorem check_001000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000101 :=
  adaptiveCornerCheck_omitted (r:=box_001000101) (main:=1) ![⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(234754012125,234754012134),
    (0,0),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100010 :=
  adaptiveCornerCheck_split box_00100010 false check_001000100 check_001000101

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

private def box_00100100 : RayRectangle := box_0010010.half false false

private def pw214 := cornerPower qLo qHi (13757465/33554432:ℚ) (2433796892681,2433796892708) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (36574183/33554432:ℚ) (11463488842629,11463488842643) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (30534681/33554432:ℚ) (8611632267978,8611632267990) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw214,pw215,pw216,pw214]⟩

private def pw217 := cornerPower qLo qHi (3683805/8388608:ℚ) (2713595268877,2713595268904) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (8899107/8388608:ℚ) (10981575084530,10981575084540) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (7353821/8388608:ℚ) (8116650456514,8116650456528) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (3159517/8388608:ℚ) (2127483567146,2127483567171) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw42,pw3,![pw217,pw218,pw219,pw220]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw33.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw221 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def shift_00100100 : Fin 3 → ℚ := ![(164297/1048576:ℚ), (3608569/16777216:ℚ), (-3922145/4194304:ℚ)]

private def mixed_00100100 : ℚ := (-23369/131072:ℚ)

private def form_00100100 : CornerBilinear := cornerBilinearOf 1 shift_00100100 mixed_00100100

private theorem check_00100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100100) (cross:=mixed_00100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100100) (ps:=profiles) box_00100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt44 pt43 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw17,pw16,pw221] (by decide +kernel) (gx:=gap3Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_00100101 : RayRectangle := box_0010010.half false true

private theorem check_00100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100101 :=
  adaptiveCornerCheck_omitted (r:=box_00100101) (main:=1) ![⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(1339159542896,1339159542917),
    (2962962962958,2962962963027),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010 :=
  adaptiveCornerCheck_split box_0010010 false check_00100100 check_00100101

private def box_0010011 : RayRectangle := box_001001.half false true

private def box_00100110 : RayRectangle := box_0010011.half false false

private theorem check_00100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100110 :=
  adaptiveCornerCheck_omitted (r:=box_00100110) (main:=1) ![⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(899171284973,899171284991),
    (1975308641971,1975308642033),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100111 : RayRectangle := box_0010011.half false true

private theorem check_00100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100111 :=
  adaptiveCornerCheck_omitted (r:=box_00100111) (main:=1) ![⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(527515193131,527515193144),
    (0,0),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010011 :=
  adaptiveCornerCheck_split box_0010011 false check_00100110 check_00100111

private theorem check_001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_split box_001001 false check_0010010 check_0010011

private theorem check_00100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 true check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half false true

private def box_001010 : RayRectangle := box_00101.half true false

private def box_0010100 : RayRectangle := box_001010.half false false

private def box_00101000 : RayRectangle := box_0010100.half true false

private def pw222 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw223 := cornerPower qLo qHi (4138343/33554432:ℚ) (362568844378,362568844389) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (29416089/33554432:ℚ) (8117002520941,8117002520956) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (25109863/33554432:ℚ) (6316033533854,6316033533877) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (8444569/33554432:ℚ) (1122882232094,1122882232114) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw222,pw136,![pw223,pw224,pw225,pw226]⟩

private def pw227 := cornerPower qLo qHi (7538925/33554432:ℚ) (938093599906,938093599924) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (30209811/33554432:ℚ) (8466866748376,8466866748388) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (24316141/33554432:ℚ) (6002534865689,6002534865713) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (5043987/33554432:ℚ) (496151155545,496151155558) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw222,pw31,![pw227,pw228,pw229,pw230]⟩

private def pw231 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def gap29Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw231.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw231 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap30Cap : ℚ := 4*(pw91.cert.values.hi)

private theorem gap30 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_uniform pw91 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00101000 : Fin 3 → ℚ := ![(227507/2097152:ℚ), (411331/2097152:ℚ), (-1662325/2097152:ℚ)]

private def mixed_00101000 : ℚ := (-71779/262144:ℚ)

private def form_00101000 : CornerBilinear := cornerBilinearOf 1 shift_00101000 mixed_00101000

private theorem check_00101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00101000) (cross:=mixed_00101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00101000) (ps:=profiles) box_00101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt39 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw16,pw168,pw54] (by decide +kernel) (gx:=gap29Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_00101001 : RayRectangle := box_0010100.half true true

private def pw232 := cornerPower qLo qHi (4626945/16777216:ℚ) (1298169697279,1298169697300) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (16344575/16777216:ℚ) (9594372980885,9594372980891) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (13015553/16777216:ℚ) (6687231533037,6687231533058) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (432641/16777216:ℚ) (30348756342,30348756346) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw22,pw13,![pw232,pw233,pw234,pw235]⟩

private def pw236 := cornerPower qLo qHi (5627033/16777216:ℚ) (1770230028962,1770230028986) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (15344487/16777216:ℚ) (8680703664260,8680703664272) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (11918489/16777216:ℚ) (5816143798835,5816143798859) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (664423/16777216:ℚ) (59902690899,59902690904) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw222,pw13,![pw236,pw237,pw238,pw239]⟩

private def shift_00101001 : Fin 3 → ℚ := ![(13405/131072:ℚ), (442509/2097152:ℚ), (-1911749/2097152:ℚ)]

private def mixed_00101001 : ℚ := (-459/2048:ℚ)

private def form_00101001 : CornerBilinear := cornerBilinearOf 1 shift_00101001 mixed_00101001

private theorem check_00101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00101001) (cross:=mixed_00101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00101001) (ps:=profiles) box_00101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt48 pt47 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw153,pw35,pw183,pw117] (by decide +kernel) (gx:=gap29Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_0010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010100 :=
  adaptiveCornerCheck_split box_0010100 true check_00101000 check_00101001

private def box_0010101 : RayRectangle := box_001010.half false true

private def pw240 := cornerPower qLo qHi (3321837/8388608:ℚ) (2303303824499,2303303824525) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (7163923/8388608:ℚ) (7786965838250,7786965838266) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (5418989/8388608:ℚ) (5002868428492,5002868428519) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (872467/8388608:ℚ) (276742300843,276742300853) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw240,pw241,pw242,pw243]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap32Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap32 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw244 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_0010101 : Fin 3 → ℚ := ![(77745/1048576:ℚ), (2930563/16777216:ℚ), (-3379519/4194304:ℚ)]

private def mixed_0010101 : ℚ := (-22905/131072:ℚ)

private def form_0010101 : CornerBilinear := cornerBilinearOf 1 shift_0010101 mixed_0010101

private theorem check_0010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010101) (cross:=mixed_0010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010101) (ps:=profiles) box_0010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt49 pt29 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw244,pw15,pw32,pw153] (by decide +kernel) (gx:=gap31Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private theorem check_001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_split box_001010 false check_0010100 check_0010101

private def box_001011 : RayRectangle := box_00101.half true true

private def box_0010110 : RayRectangle := box_001011.half false false

private theorem check_0010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010110 :=
  adaptiveCornerCheck_omitted (r:=box_0010110) (main:=1) ![⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010111 : RayRectangle := box_001011.half false true

private theorem check_0010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010111 :=
  adaptiveCornerCheck_omitted (r:=box_0010111) (main:=1) ![⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(123456790122,123456790128),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_split box_001011 false check_0010110 check_0010111

private theorem check_00101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_split box_00101 true check_001010 check_001011

private theorem check_0010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 false check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def box_001100 : RayRectangle := box_00110.half false false

private def pw245 := cornerPower qLo qHi (1812231/2097152:ℚ) (7933913428621,7933913428636) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (2382073/2097152:ℚ) (12237375886890,12237375886910) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw245,pw246,pw245,pw245]⟩

private def pw247 := cornerPower qLo qHi (15719181/33554432:ℚ) (3006354471973,3006354472000) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (34612467/33554432:ℚ) (10504358020469,10504358020475) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (28302093/33554432:ℚ) (7635220818516,7635220818532) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (11524877/33554432:ℚ) (1838219461509,1838219461533) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw81,pw3,![pw247,pw248,pw249,pw250]⟩

private def pw251 := cornerPower qLo qHi (7772443/8388608:ℚ) (8861075982274,8861075982284) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (9004773/8388608:ℚ) (11188959270653,11188959270664) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (6723867/8388608:ℚ) (7042573803994,7042573804014) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw81,pw0,![pw251,pw252,pw253,pw253]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw90.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw90 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap34Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw254 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_001100 : Fin 3 → ℚ := ![(66949/524288:ℚ), (1811567/8388608:ℚ), (-7908503/8388608:ℚ)]

private def mixed_001100 : ℚ := (-16545/131072:ℚ)

private def form_001100 : CornerBilinear := cornerBilinearOf 1 shift_001100 mixed_001100

private theorem check_001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001100) (cross:=mixed_001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001100) (ps:=profiles) box_001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt51 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw254,pw15,pw90] (by decide +kernel) (gx:=gap33Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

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

private def pw255 := cornerPower qLo qHi (7344395/16777216:ℚ) (2700055678633,2700055678660) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (9432821/16777216:ℚ) (4014535178957,4014535178985) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (24121611/16777216:ℚ) (17779807407500,17779807407572) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw136,pw0,![pw255,pw255,pw256,pw257]⟩

private def pw258 := cornerPower qLo qHi (3566443/8388608:ℚ) (2577854302430,2577854302456) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (4822165/8388608:ℚ) (4158140887644,4158140887671) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw136,pw136,![pw258,pw259,pw258,pw259]⟩

private def gap35Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap35 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw260 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def pw261 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_010 : Fin 3 → ℚ := ![(202841/8388608:ℚ), (627861/4194304:ℚ), (-6088673/8388608:ℚ)]

private def mixed_010 : ℚ := (-598909/8388608:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 1 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt29 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw260,pw168,pw168,pw261] (by decide +kernel) (gx:=gap19Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw262 := cornerPower qLo qHi (20933747/33554432:ℚ) (4734090486601,4734090486628) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (29397901/33554432:ℚ) (8109049426589,8109049426603) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (4156531/33554432:ℚ) (365097708554,365097708565) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw262,pw263,pw262,pw264]⟩

private def pw265 := cornerPower qLo qHi (2525553/8388608:ℚ) (1491784496255,1491784496277) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (5863055/8388608:ℚ) (5668052070509,5668052070534) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (4622705/8388608:ℚ) (3888854167452,3888854167480) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (3765903/8388608:ℚ) (2810069889235,2810069889262) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw13,pw136,![pw265,pw266,pw267,pw268]⟩

private def pw269 := cornerPower qLo qHi (25199645/33554432:ℚ) (6351864792907,6351864792929) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (25132003/33554432:ℚ) (6324862475844,6324862475866) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (16811037/33554432:ℚ) (3343989971072,3343989971099) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (33821/33554432:ℚ) (178057102,178057105) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw269,pw270,pw271,pw272]⟩

private def gap36Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap36 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw273 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def shift_01100 : Fin 3 → ℚ := ![(172097/4194304:ℚ), (2652797/16777216:ℚ), (-1738129/2097152:ℚ)]

private def mixed_01100 : ℚ := (-243691/2097152:ℚ)

private def form_01100 : CornerBilinear := cornerBilinearOf 1 shift_01100 mixed_01100

private theorem check_01100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100) (cross:=mixed_01100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100) (ps:=profiles) box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt56 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw273,pw169,pw260,pw34] (by decide +kernel) (gx:=gap2Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private def box_01101 : RayRectangle := box_0110.half true true

private def pw274 := cornerPower qLo qHi (9123777/8388608:ℚ) (11424231077472,11424231077486) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (7653439/8388608:ℚ) (8647005845762,8647005845773) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (4929473/8388608:ℚ) (4305751349881,4305751349909) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw274,pw275,pw276,pw276]⟩

private def pw277 := cornerPower qLo qHi (40909957/33554432:ℚ) (13690906212195,13690906212226) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (26198907/33554432:ℚ) (6755683288413,6755683288434) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (15744133/33554432:ℚ) (3013921688564,3013921688591) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw277,pw278,pw279,pw279]⟩

private def pw280 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def shift_01101 : Fin 3 → ℚ := ![(77357/4194304:ℚ), (396367/2097152:ℚ), (-7470655/8388608:ℚ)]

private def mixed_01101 : ℚ := (-148951/2097152:ℚ)

private def form_01101 : CornerBilinear := cornerBilinearOf 1 shift_01101 mixed_01101

private theorem check_01101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101) (cross:=mixed_01101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101) (ps:=profiles) box_01101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt59 pt58 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw280,pw15,pw231,pw37] (by decide +kernel) (gx:=gap2Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private theorem check_0110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw281 := cornerPower qLo qHi (22712209/16777216:ℚ) (16161629377576,16161629377631) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (10842223/16777216:ℚ) (5005974541476,5005974541503) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (5934993/16777216:ℚ) (1926224590752,1926224590777) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw136,pw0,![pw281,pw282,pw283,pw283]⟩

private def gap37Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap37 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap38Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap38 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw284 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw285 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def shift_0111 : Fin 3 → ℚ := ![(3843/524288:ℚ), (627861/4194304:ℚ), (-7190715/8388608:ℚ)]

private def mixed_0111 : ℚ := (-350901/4194304:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 1 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt60 pt55 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw284,pw273,pw285,pw37] (by decide +kernel) (gx:=gap37Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private theorem check_011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw286 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw287 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt62 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw286,pw286,pw286,pw287]⟩

private def pw288 := cornerPower qLo qHi (66169497/33554432:ℚ) (29337157251162,29337157251377) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (939367/33554432:ℚ) (34569142307,34569142311) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw288,pw289,pw289,pw289]⟩

private def gap39Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap39 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw290 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw291 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def shift_1 : Fin 3 → ℚ := ![(-952721/16777216:ℚ), (704701/8388608:ℚ), (-3319847/4194304:ℚ)]

private def mixed_1 : ℚ := (-1507571/8388608:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 1 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt61 pt62 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw290,pw291,pw285,pw290] (by decide +kernel) (gx:=gap38Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 1 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(607/7920:ℚ), (911/1980:ℚ), (1223/2640:ℚ), (0:ℚ)], ![(607/8000:ℚ), (911/2000:ℚ), (3669/8000:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (223/495:ℚ), (749/1584:ℚ), (0:ℚ)], ![(607/8000:ℚ), (223/500:ℚ), (749/1600:ℚ), (1/100:ℚ)], ![(59/880:ℚ), (911/1980:ℚ), (749/1584:ℚ), (0:ℚ)], ![(531/8000:ℚ), (911/2000:ℚ), (749/1600:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(1223/2640:ℚ), (911/1980:ℚ), (607/7920:ℚ)], ![(3836451009/8388608000:ℚ), (3833388159/8388608000:ℚ), (11230763/131072000:ℚ)], ![(749/1584:ℚ), (223/495:ℚ), (607/7920:ℚ)], ![(783258211/1677721600:ℚ), (3753548233/8388608000:ℚ), (89846089/1048576000:ℚ)], ![(749/1584:ℚ), (911/1980:ℚ), (59/880:ℚ)], ![(391578927/838860800:ℚ), (3833614649/8388608000:ℚ), (639204081/8388608000:ℚ)]]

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


end HlawkaExplicitHighZeroBox10101000Ray1
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox10010100Ray1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(247/1980:ℚ), (689/1760:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (689/1760:ℚ), (247/1980:ℚ)]⟩,
  ⟨![(247/2000:ℚ), (6201/16000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(994561061/2097152000:ℚ), (3297550333/8388608000:ℚ), (1112813423/8388608000:ℚ)]⟩,
  ⟨![(247/1980:ℚ), (815/2112:ℚ), (15503/31680:ℚ), (0:ℚ)],![(15503/31680:ℚ), (815/2112:ℚ), (247/1980:ℚ)]⟩,
  ⟨![(247/2000:ℚ), (489/1280:ℚ), (15503/32000:ℚ), (1/100:ℚ)],![(2011959821/4194304000:ℚ), (325176767/838860800:ℚ), (69557543/524288000:ℚ)]⟩,
  ⟨![(755/6336:ℚ), (689/1760:ℚ), (15503/31680:ℚ), (0:ℚ)],![(15503/31680:ℚ), (689/1760:ℚ), (755/6336:ℚ)]⟩,
  ⟨![(151/1280:ℚ), (6201/16000:ℚ), (15503/32000:ℚ), (1/100:ℚ)],![(4019062717/8388608000:ℚ), (1651157849/4194304000:ℚ), (213445917/1677721600:ℚ)]⟩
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

private def pw1 := cornerPower qLo qHi (16167201/16777216:ℚ) (9429871744641,9429871744648) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (17387231/16777216:ℚ) (10582386163518,10582386163525) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw4 := cornerPower qLo qHi (3585299/4194304:ℚ) (7798468701169,7798468701185) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (4109587/4194304:ℚ) (9681764108551,9681764108556) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (4279021/4194304:ℚ) (10322018374725,10322018374730) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw8 := cornerPower qLo qHi (1957747/2097152:ℚ) (8967097119320,8967097119330) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (2105485/2097152:ℚ) (10063051383201,10063051383204) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (2088819/2097152:ℚ) (9937094999680,9937094999683) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (27672327/33554432:ℚ) (7367700530514,7367700530532) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (31866631/33554432:ℚ) (9214569762827,9214569762835) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (33145081/33554432:ℚ) (9807331854522,9807331854526) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (29769479/33554432:ℚ) (8272100020419,8272100020432) (by decide +kernel)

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

private def pw19 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def pw20 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def pw21 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def shift_000000000 : Fin 3 → ℚ := ![(20603/524288:ℚ), (1888809/8388608:ℚ), (-774349/1048576:ℚ)]

private def mixed_000000000 : ℚ := (385/131072:ℚ)

private def form_000000000 : CornerBilinear := cornerBilinearOf 1 shift_000000000 mixed_000000000

private theorem check_000000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000000) (cross:=mixed_000000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000000) (ps:=profiles) box_000000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw20,pw21,pw20] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_000000001 : RayRectangle := box_00000000.half true true

private def pw22 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw23 := cornerPower qLo qHi (12527755/16777216:ℚ) (6294378070986,6294378071008) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (16722059/16777216:ℚ) (9947942688088,9947942688092) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (16832373/16777216:ℚ) (10052157521370,10052157521373) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw22,![pw23,pw24,pw25,pw23]⟩

private def pw26 := cornerPower qLo qHi (12023389/16777216:ℚ) (5897487440575,5897487440599) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (16217693/16777216:ℚ) (9476592393788,9476592393795) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (16288163/16777216:ℚ) (9541941199518,9541941199524) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (13071965/16777216:ℚ) (6733227959187,6733227959207) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw7,pw22,![pw26,pw27,pw28,pw29]⟩

private def pw30 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw30.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw31 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.1)

private def pw32 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_000000001 : Fin 3 → ℚ := ![(23921/524288:ℚ), (2029845/8388608:ℚ), (-754201/1048576:ℚ)]

private def mixed_000000001 : ℚ := (1333/131072:ℚ)

private def form_000000001 : CornerBilinear := cornerBilinearOf 1 shift_000000001 mixed_000000001

private theorem check_000000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000001) (cross:=mixed_000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000001) (ps:=profiles) box_000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt3 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw20,pw31,pw32] (by decide +kernel) (gx:=gap0Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private theorem check_00000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000000 :=
  adaptiveCornerCheck_split box_00000000 true check_000000000 check_000000001

private def box_00000001 : RayRectangle := box_0000000.half false true

private def pw33 := cornerPower qLo qHi (15156751/16777216:ℚ) (8512974116699,8512974116711) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (16300529/16777216:ℚ) (9553425625105,9553425625111) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (17253903/16777216:ℚ) (10454059361099,10454059361105) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw33,pw33,pw34,pw35]⟩

private def pw36 := cornerPower qLo qHi (23038175/33554432:ℚ) (5510268242751,5510268242776) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (31426783/33554432:ℚ) (9013799065542,9013799065551) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (31487777/33554432:ℚ) (9041542514287,9041542514297) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (27232479/33554432:ℚ) (7182952554253,7182952554272) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw22,![pw36,pw37,pw38,pw39]⟩

private def gap3Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw18.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw40 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.1)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw30.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00000001 : Fin 3 → ℚ := ![(22757/524288:ℚ), (1973271/8388608:ℚ), (-3055165/4194304:ℚ)]

private def mixed_00000001 : ℚ := (1847/262144:ℚ)

private def form_00000001 : CornerBilinear := cornerBilinearOf 1 shift_00000001 mixed_00000001

private theorem check_00000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000001) (cross:=mixed_00000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000001) (ps:=profiles) box_00000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt5 pt6 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw19,pw31,pw31] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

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

private def pw41 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (24551129/33554432:ℚ) (6094734433617,6094734433641) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (32939737/33554432:ℚ) (9711205060594,9711205060599) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (33120551/33554432:ℚ) (9795830359414,9795830359418) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (25599705/33554432:ℚ) (6512432594738,6512432594760) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw41,pw22,![pw42,pw43,pw44,pw45]⟩

private def pw46 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw47 := cornerPower qLo qHi (11374519/16777216:ℚ) (5401062010299,5401062010325) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (16617399/16777216:ℚ) (9849440287671,9849440287675) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (16412745/16777216:ℚ) (9657874543300,9657874543305) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (11898807/16777216:ℚ) (5800928086389,5800928086413) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw41,pw46,![pw47,pw48,pw49,pw50]⟩

private def pw51 := cornerPower qLo qHi (1390329/2097152:ℚ) (5212723091995,5212723092021) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (2045689/2097152:ℚ) (9613859715199,9613859715205) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (2017543/2097152:ℚ) (9405055484783,9405055484790) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (1521401/2097152:ℚ) (6012818318703,6012818318726) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw7,pw46,![pw51,pw52,pw53,pw54]⟩

private def pw55 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.1)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw16.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw56 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def gap6Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-11/16:ℚ) pw56.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw56 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw57 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def shift_00000010010 : Fin 3 → ℚ := ![(26861/524288:ℚ), (535377/2097152:ℚ), (-183907/262144:ℚ)]

private def mixed_00000010010 : ℚ := (577/32768:ℚ)

private def form_00000010010 : CornerBilinear := cornerBilinearOf 1 shift_00000010010 mixed_00000010010

private theorem check_00000010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000010010) (cross:=mixed_00000010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000010010) (ps:=profiles) box_00000010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt9 pt5 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw30,pw20,pw20,pw57] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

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

private def pw58 := cornerPower qLo qHi (61/64:ℚ) (9267301907931,9267301907939) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (2812143/4194304:ℚ) (5306581550591,5306581550617) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (4122863/4194304:ℚ) (9731383624557,9731383624562) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (4069137/4194304:ℚ) (9531158879014,9531158879020) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (3008751/4194304:ℚ) (5906519795750,5906519795774) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw58,pw46,![pw59,pw60,pw61,pw62]⟩

private def pw63 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw64 := cornerPower qLo qHi (20703739/33554432:ℚ) (4651913260598,4651913260624) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (33286651/33554432:ℚ) (9873807703871,9873807703874) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (32249349/33554432:ℚ) (9390587789469,9390587789476) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (22276603/33554432:ℚ) (5224367303744,5224367303770) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw58,pw63,![pw64,pw65,pw66,pw67]⟩

private def pw68 := cornerPower qLo qHi (20452251/33554432:ℚ) (4562670956274,4562670956301) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (33035163/33554432:ℚ) (9755832954265,9755832954269) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (31976549/33554432:ℚ) (9264996913869,9264996913877) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (22549403/33554432:ℚ) (5326132255028,5326132255053) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw7,pw63,![pw68,pw69,pw70,pw71]⟩

private def pw72 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.1)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-61/64:ℚ) (-15/16:ℚ) pw16.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-61/64:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw73 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def gap8Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-5/8:ℚ) pw73.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw73 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000000100111 : Fin 3 → ℚ := ![(911/16384:ℚ), (4445257/16777216:ℚ), (-720917/1048576:ℚ)]

private def mixed_000000100111 : ℚ := (49/2048:ℚ)

private def form_000000100111 : CornerBilinear := cornerBilinearOf 1 shift_000000100111 mixed_000000100111

private theorem check_000000100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000100111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000100111) (cross:=mixed_000000100111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000100111) (ps:=profiles) box_000000100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt12 pt10 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw56,pw20,pw20,pw30] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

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

private def pw74 := cornerPower qLo qHi (19446529/33554432:ℚ) (4212210120093,4212210120121) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (32029441/33554432:ℚ) (9289298391225,9289298391233) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (30885119/33554432:ℚ) (8768804326882,8768804326893) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (23640833/33554432:ℚ) (5740472272224,5740472272248) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw3,pw63,![pw74,pw75,pw76,pw77]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw73.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw73 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw78 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def pw79 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_000000110 : Fin 3 → ℚ := ![(57259/1048576:ℚ), (4387077/16777216:ℚ), (-90885/131072:ℚ)]

private def mixed_000000110 : ℚ := (2881/131072:ℚ)

private def form_000000110 : CornerBilinear := cornerBilinearOf 1 shift_000000110 mixed_000000110

private theorem check_000000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000110) (cross:=mixed_000000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000110) (ps:=profiles) box_000000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt13 pt7 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw78,pw20,pw20,pw79] (by decide +kernel) (gx:=gap3Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_000000111 : RayRectangle := box_00000011.half true true

private def box_0000001110 : RayRectangle := box_000000111.half false false

private def box_00000011100 : RayRectangle := box_0000001110.half true false

private def pw80 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.1)

private def pw81 := cornerPower qLo qHi (9334331/16777216:ℚ) (3948302156681,3948302156709) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (16674363/16777216:ℚ) (9903007985274,9903007985278) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (15831493/16777216:ℚ) (9121412133484,9121412133492) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (10382907/16777216:ℚ) (4674039064864,4674039064891) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw7,pw80,![pw81,pw82,pw83,pw84]⟩

private def pw85 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (623417/1048576:ℚ) (4386132543936,4386132543964) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (1016633/1048576:ℚ) (9521489718202,9521489718208) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (982215/1048576:ℚ) (9015661622061,9015661622070) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (721721/1048576:ℚ) (5531852967458,5531852967483) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw85,pw63,![pw86,pw87,pw88,pw89]⟩

private def pw90 := cornerPower qLo qHi (9083411/16777216:ℚ) (3781408250193,3781408250221) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (16423443/16777216:ℚ) (9667853949540,9667853949545) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (15558125/16777216:ℚ) (8873040115690,8873040115700) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (10656275/16777216:ℚ) (4870582977321,4870582977347) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw85,pw80,![pw90,pw91,pw92,pw93]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-29/32:ℚ) pw32.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-29/32:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw94 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def gap11Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-9/16:ℚ) pw94.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-9/16:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw94 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00000011100 : Fin 3 → ℚ := ![(32051/524288:ℚ), (4626467/16777216:ℚ), (-703003/1048576:ℚ)]

private def mixed_00000011100 : ℚ := (1067/32768:ℚ)

private def form_00000011100 : CornerBilinear := cornerBilinearOf 1 shift_00000011100 mixed_00000011100

private theorem check_00000011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000011100) (cross:=mixed_00000011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000011100) (ps:=profiles) box_00000011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt15 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw73,pw20,pw19,pw78] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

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

private def pw95 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw96 := cornerPower qLo qHi (1024697/2097152:ℚ) (3213823850938,3213823850965) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (2073273/2097152:ℚ) (9820131888339,9820131888344) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (1924423/2097152:ℚ) (8726384565763,8726384565774) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (1221305/2097152:ℚ) (4244647732017,4244647732044) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw85,pw95,![pw96,pw97,pw98,pw99]⟩

private def pw100 := cornerPower qLo qHi (3973727/8388608:ℚ) (3059796541674,3059796541702) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (8168031/8388608:ℚ) (9586453833586,9586453833592) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (7560609/8388608:ℚ) (8481363856049,8481363856062) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (5022303/8388608:ℚ) (4434972953259,4434972953286) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw3,pw95,![pw100,pw101,pw102,pw103]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw18.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw104 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap13Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw104.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw104 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000001111 : Fin 3 → ℚ := ![(4291/65536:ℚ), (593345/2097152:ℚ), (-1382481/2097152:ℚ)]

private def mixed_0000001111 : ℚ := (2571/65536:ℚ)

private def form_0000001111 : CornerBilinear := cornerBilinearOf 1 shift_0000001111 mixed_0000001111

private theorem check_0000001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000001111) (cross:=mixed_0000001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000001111) (ps:=profiles) box_0000001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt18 pt14 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw73,pw20,pw16,pw78] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_000000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000111 :=
  adaptiveCornerCheck_split box_000000111 false check_0000001110 check_0000001111

private theorem check_00000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000011 :=
  adaptiveCornerCheck_split box_00000011 true check_000000110 check_000000111

private theorem check_0000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001 :=
  adaptiveCornerCheck_split box_0000001 false check_00000010 check_00000011

private theorem check_000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000 :=
  adaptiveCornerCheck_split box_000000 true check_0000000 check_0000001

private def box_000001 : RayRectangle := box_00000.half false true

private def pw105 := cornerPower qLo qHi (28292601/33554432:ℚ) (7631162583779,7631162583795) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (30427655/33554432:ℚ) (8563840322849,8563840322861) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (36681209/33554432:ℚ) (11516702346911,11516702346925) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw22,pw0,![pw105,pw105,pw106,pw107]⟩

private def pw108 := cornerPower qLo qHi (13896359/33554432:ℚ) (2472856433622,2472856433649) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (30673575/33554432:ℚ) (8673800943168,8673800943180) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (28046681/33554432:ℚ) (7526299205431,7526299205448) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (22284967/33554432:ℚ) (5227476623887,5227476623913) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw22,pw95,![pw108,pw109,pw110,pw111]⟩

private def pw112 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def gap14Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw104.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw104 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw113 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_000001 : Fin 3 → ℚ := ![(120955/2097152:ℚ), (4420151/16777216:ℚ), (-2936761/4194304:ℚ)]

private def mixed_000001 : ℚ := (1397/65536:ℚ)

private def form_000001 : CornerBilinear := cornerBilinearOf 1 shift_000001 mixed_000001

private theorem check_000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000001) (cross:=mixed_000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000001) (ps:=profiles) box_000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt19 pt20 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw20,pw20,pw113] (by decide +kernel) (gx:=gap2Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_00000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000 :=
  adaptiveCornerCheck_split box_00000 false check_000000 check_000001

private def box_00001 : RayRectangle := box_0000.half false true

private def pw114 := cornerPower qLo qHi (5919447/8388608:ℚ) (5754701309554,5754701309578) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (6663465/8388608:ℚ) (6942564915833,6942564915853) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (10113751/8388608:ℚ) (13450374909404,13450374909434) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw95,pw0,![pw114,pw114,pw115,pw116]⟩

private def pw117 := cornerPower qLo qHi (2408291/8388608:ℚ) (1383504378104,1383504378126) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (6602595/8388608:ℚ) (6842316215033,6842316215054) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (5980317/8388608:ℚ) (5848774597244,5848774597268) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw95,pw95,![pw117,pw118,pw119,pw118]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw104.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw104 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw120 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw121 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.1)

private def shift_00001 : Fin 3 → ℚ := ![(282727/4194304:ℚ), (2271301/8388608:ℚ), (-1238195/2097152:ℚ)]

private def mixed_00001 : ℚ := (175809/1048576:ℚ)

private def form_00001 : CornerBilinear := cornerBilinearOf 1 shift_00001 mixed_00001

private theorem check_00001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00001) (cross:=mixed_00001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00001) (ps:=profiles) box_00001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt21 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw16,pw16,pw121] (by decide +kernel) (gx:=gap15Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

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

private def box_00010010 : RayRectangle := box_0001001.half true false

private def pw122 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw123 := cornerPower qLo qHi (6197297/16777216:ℚ) (2062888928979,2062888929004) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (16683057/16777216:ℚ) (9911193061432,9911193061435) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (14774223/16777216:ℚ) (8174965068187,8174965068201) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (8294449/16777216:ℚ) (3274226279525,3274226279552) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw3,pw122,![pw123,pw124,pw125,pw126]⟩

private def pw127 := cornerPower qLo qHi (10416063/33554432:ℚ) (1565905956127,1565905956149) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (31387583/33554432:ℚ) (8995985350256,8995985350265) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (27332673/33554432:ℚ) (7224884342371,7224884342390) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (18804671/33554432:ℚ) (3993990701916,3993990701944) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw22,pw122,![pw127,pw128,pw129,pw130]⟩

private def pw131 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap16Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw131.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw131 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010010 : Fin 3 → ℚ := ![(178675/2097152:ℚ), (5241529/16777216:ℚ), (-315759/524288:ℚ)]

private def mixed_00010010 : ℚ := (10009/131072:ℚ)

private def form_00010010 : CornerBilinear := cornerBilinearOf 1 shift_00010010 mixed_00010010

private theorem check_00010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010010) (cross:=mixed_00010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010010) (ps:=profiles) box_00010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt24 pt21 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw104,pw20,pw32,pw56] (by decide +kernel) (gx:=gap2Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_00010011 : RayRectangle := box_0001001.half true true

private def box_000100110 : RayRectangle := box_00010011.half false false

private def box_0001001100 : RayRectangle := box_000100110.half true false

private theorem check_0001001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001100 :=
  adaptiveCornerCheck_omitted (r:=box_0001001100) (main:=1) ![⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1840611287094,1840611287117),
    (5634096291049,5634096291111),
    (5064145854069,5064145854135)⟩,⟨(3333333333331,3333333333358),
    (7142184228789,7142184228836),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001001101 : RayRectangle := box_000100110.half true true

private theorem check_0001001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001101 :=
  adaptiveCornerCheck_omitted (r:=box_0001001101) (main:=1) ![⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1339159542896,1339159542917),
    (5064145854069,5064145854135),
    (4444444444440,4444444444509)⟩,⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100110 :=
  adaptiveCornerCheck_split box_000100110 true check_0001001100 check_0001001101

private def box_000100111 : RayRectangle := box_00010011.half false true

private def pw132 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw133 := cornerPower qLo qHi (712763/2097152:ℚ) (1807807683201,1807807683225) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (2023483/2097152:ℚ) (9448981080880,9448981080887) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (1777605/2097152:ℚ) (7694992106981,7694992106998) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (1105979/2097152:ℚ) (3627152544699,3627152544727) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw132,pw122,![pw133,pw134,pw135,pw136]⟩

private def pw137 := cornerPower qLo qHi (3994965/16777216:ℚ) (1028585519857,1028585519875) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (16577877/16777216:ℚ) (9812337708603,9812337708607) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (13830827/16777216:ℚ) (7363197107034,7363197107052) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (7140693/16777216:ℚ) (2582327676748,2582327676774) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw132,pw112,![pw137,pw138,pw139,pw140]⟩

private def pw141 := cornerPower qLo qHi (3510437/16777216:ℚ) (837995942967,837995942984) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (16093349/16777216:ℚ) (9361689514511,9361689514518) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (13266779/16777216:ℚ) (6892965379014,6892965379034) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (7704741/16777216:ℚ) (2913017799558,2913017799585) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw22,pw112,![pw141,pw142,pw143,pw144]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw30.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw145 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap18Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw145.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw145 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw146 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_000100111 : Fin 3 → ℚ := ![(58849/524288:ℚ), (729647/2097152:ℚ), (-1068969/2097152:ℚ)]

private def mixed_000100111 : ℚ := (19089/131072:ℚ)

private def form_000100111 : CornerBilinear := cornerBilinearOf 1 shift_000100111 mixed_000100111

private theorem check_000100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100111) (cross:=mixed_000100111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100111) (ps:=profiles) box_000100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt27 pt25 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw146,pw20,pw18,pw94] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_00010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010011 :=
  adaptiveCornerCheck_split box_00010011 false check_000100110 check_000100111

private theorem check_0001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001 :=
  adaptiveCornerCheck_split box_0001001 true check_00010010 check_00010011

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

private def pw147 := cornerPower qLo qHi (806643/8388608:ℚ) (244387852766,244387852775) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (7098099/8388608:ℚ) (7673869006834,7673869006851) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (5484813/8388608:ℚ) (5099527296349,5099527296376) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (5000947/8388608:ℚ) (4405120076868,4405120076896) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw95,pw112,![pw147,pw148,pw149,pw150]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw145.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw145 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw151 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def shift_000110 : Fin 3 → ℚ := ![(868895/4194304:ℚ), (3473189/8388608:ℚ), (-637251/2097152:ℚ)]

private def mixed_000110 : ℚ := (468893/1048576:ℚ)

private def form_000110 : CornerBilinear := cornerBilinearOf 1 shift_000110 mixed_000110

private theorem check_000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000110) (cross:=mixed_000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000110) (ps:=profiles) box_000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt28 pt23 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw151,pw19,pw120,pw79] (by decide +kernel) (gx:=gap15Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_000111 : RayRectangle := box_00011.half true true

private def box_0001110 : RayRectangle := box_000111.half true false

private def box_00011100 : RayRectangle := box_0001110.half false false

private def pw152 := cornerPower qLo qHi (1882167/16777216:ℚ) (312023832398,312023832409) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (16562231/16777216:ℚ) (9797663794376,9797663794380) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (12797897/16777216:ℚ) (6510855725499,6510855725521) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (6076471/16777216:ℚ) (1999507422112,1999507422137) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw22,pw40,![pw152,pw153,pw154,pw155]⟩

private def pw156 := cornerPower qLo qHi (5102751/33554432:ℚ) (505343903739,505343903752) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (30268575/33554432:ℚ) (8492985475384,8492985475397) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (24257377/33554432:ℚ) (5979559459594,5979559459618) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (17685663/33554432:ℚ) (3623903994551,3623903994579) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw63,pw112,![pw156,pw157,pw158,pw159]⟩

private def pw160 := cornerPower qLo qHi (981649/16777216:ℚ) (111202823630,111202823637) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (15661713/16777216:ℚ) (8966858460260,8966858460270) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (11601263/16777216:ℚ) (5572702124850,5572702124875) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (7273105/16777216:ℚ) (2658633980122,2658633980149) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw63,pw40,![pw160,pw161,pw162,pw163]⟩

private def pw164 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap20Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw164.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw164 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw165 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw166 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_00011100 : Fin 3 → ℚ := ![(413203/2097152:ℚ), (1795329/4194304:ℚ), (-228433/1048576:ℚ)]

private def mixed_00011100 : ℚ := (117087/262144:ℚ)

private def form_00011100 : CornerBilinear := cornerBilinearOf 1 shift_00011100 mixed_00011100

private theorem check_00011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011100) (cross:=mixed_00011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011100) (ps:=profiles) box_00011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt30 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw165,pw20,pw79,pw166] (by decide +kernel) (gx:=gap9Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_00011101 : RayRectangle := box_0001110.half false true

private def pw167 := cornerPower qLo qHi (88007/8388608:ℚ) (7296011576,7296011579) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (7428039/8388608:ℚ) (8246868250217,8246868250230) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (5154873/8388608:ℚ) (4621946570061,4621946570088) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (4282311/8388608:ℚ) (3444866627997,3444866628025) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw95,pw40,![pw167,pw168,pw169,pw170]⟩

private def pw171 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def shift_00011101 : Fin 3 → ℚ := ![(750791/2097152:ℚ), (1108657/2097152:ℚ), (70561/524288:ℚ)]

private def mixed_00011101 : ℚ := (264909/262144:ℚ)

private def form_00011101 : CornerBilinear := cornerBilinearOf 1 shift_00011101 mixed_00011101

private theorem check_00011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011101) (cross:=mixed_00011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011101) (ps:=profiles) box_00011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt32 pt29 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw171,pw16,pw30,pw73] (by decide +kernel) (gx:=gap13Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_0001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001110 :=
  adaptiveCornerCheck_split box_0001110 false check_00011100 check_00011101

private def box_0001111 : RayRectangle := box_000111.half true true

private def box_00011110 : RayRectangle := box_0001111.half false false

private def box_000111100 : RayRectangle := box_00011110.half true false

private theorem check_000111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111100 :=
  adaptiveCornerCheck_omitted (r:=box_000111100) (main:=1) ![⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩,⟨(2398568731244,2398568731270),
    (6666666666663,6666666666715),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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

private def box_000111110 : RayRectangle := box_00011111.half true false

private def pw172 := cornerPower qLo qHi (581003/33554432:ℚ) (16142663863,16142663867) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (32038283/33554432:ℚ) (9293363181282,9293363181289) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (22487669/33554432:ℚ) (5303039684311,5303039684337) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (13163915/33554432:ℚ) (2269483319980,2269483320006) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw63,pw17,![pw172,pw173,pw174,pw175]⟩

private def pw176 := cornerPower qLo qHi (586715/33554432:ℚ) (16394924413,16394924416) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (30870565/33554432:ℚ) (8762255966127,8762255966138) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (19461083/33554432:ℚ) (4217207752843,4217207752870) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (16190501/33554432:ℚ) (3150473610138,3150473610165) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw95,pw17,![pw176,pw177,pw178,pw179]⟩

private def pw180 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.1)

private def gap21Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw180.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw180 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000111110 : Fin 3 → ℚ := ![(686493/1048576:ℚ), (6177547/8388608:ℚ), (1884041/1048576:ℚ)]

private def mixed_000111110 : ℚ := (13861/4096:ℚ)

private def form_000111110 : CornerBilinear := cornerBilinearOf 1 shift_000111110 mixed_000111110

private theorem check_000111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000111110) (cross:=mixed_000111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000111110) (ps:=profiles) box_000111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt34 pt33 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw180,pw19,pw78,pw166] (by decide +kernel) (gx:=gap13Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_000111111 : RayRectangle := box_00011111.half true true

private def pw181 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw182 := cornerPower qLo qHi (20961/2097152:ℚ) (6756621919,6756621922) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (2076191/2097152:ℚ) (9842047006315,9842047006319) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (1331681/2097152:ℚ) (4868535181621,4868535181648) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (765471/2097152:ℚ) (2024230964363,2024230964388) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw63,pw181,![pw182,pw183,pw184,pw185]⟩

private def pw186 := cornerPower qLo qHi (1993499/33554432:ℚ) (113926248341,113926248348) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (31560933/33554432:ℚ) (9074859399293,9074859399302) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (18770715/33554432:ℚ) (3982565935217,3982565935245) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (14783717/33554432:ℚ) (2727764294499,2727764294526) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw95,pw181,![pw186,pw187,pw188,pw189]⟩

private def gap22Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap22 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_000111111 : Fin 3 → ℚ := ![(439029/2097152:ℚ), (8151225/16777216:ℚ), (-579957/262144:ℚ)]

private def mixed_000111111 : ℚ := (-490405/131072:ℚ)

private def form_000111111 : CornerBilinear := cornerBilinearOf 1 shift_000111111 mixed_000111111

private theorem check_000111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000111111) (cross:=mixed_000111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000111111) (ps:=profiles) box_000111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt36 pt35 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw180,pw20,pw56,pw104] (by decide +kernel) (gx:=gap13Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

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

private def pw190 := cornerPower qLo qHi (3761983/33554432:ℚ) (311715022017,311715022028) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (37316415/33554432:ℚ) (11834394852351,11834394852368) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (29792449/33554432:ℚ) (8282218669123,8282218669137) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw0,pw181,![pw190,pw191,pw192,pw190]⟩

private def pw193 := cornerPower qLo qHi (432349/16777216:ℚ) (30316297777,30316297781) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (19306717/16777216:ℚ) (12492936731451,12492936731472) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (14247715/16777216:ℚ) (7718053753764,7718053753781) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw0,pw40,![pw193,pw194,pw195,pw193]⟩

private def pw196 := cornerPower qLo qHi (2017797/33554432:ℚ) (116134965905,116134965911) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (35572229/33554432:ℚ) (10969744988839,10969744988849) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (27342331/33554432:ℚ) (7228931031710,7228931031729) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (6212101/33554432:ℚ) (690234917997,690234918012) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw3,pw181,![pw196,pw197,pw198,pw199]⟩

private def pw200 := cornerPower qLo qHi (58355/8388608:ℚ) (3804224718,3804224722) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (9378829/8388608:ℚ) (11934528058582,11934528058600) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (6349811/8388608:ℚ) (6431790783280,6431790783303) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (990221/8388608:ℚ) (338237484363,338237484374) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw3,pw40,![pw200,pw201,pw202,pw203]⟩

private def gap23Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap23 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw204 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw205 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def shift_00100000 : Fin 3 → ℚ := ![(176483/1048576:ℚ), (6585711/16777216:ℚ), (4368411/2097152:ℚ)]

private def mixed_00100000 : ℚ := (161517/65536:ℚ)

private def form_00100000 : CornerBilinear := cornerBilinearOf 1 shift_00100000 mixed_00100000

private theorem check_00100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100000) (cross:=mixed_00100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100000) (ps:=profiles) box_00100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt39 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw164,pw204,pw32,pw205] (by decide +kernel) (gx:=gap1Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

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

private def pw206 := cornerPower qLo qHi (1226251/33554432:ℚ) (52739817584,52739817589) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (40716789/33554432:ℚ) (13588587099702,13588587099733) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (26392075/33554432:ℚ) (6834801212022,6834801212042) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw0,pw112,![pw206,pw207,pw208,pw206]⟩

private def pw209 := cornerPower qLo qHi (1776051/33554432:ℚ) (94868305299,94868305305) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (35972685/33554432:ℚ) (11166119291581,11166119291592) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (22747571/33554432:ℚ) (5400509987467,5400509987492) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (6612557/33554432:ℚ) (762076233138,762076233154) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw22,pw40,![pw209,pw210,pw211,pw212]⟩

private def pw213 := cornerPower qLo qHi (2441713/16777216:ℚ) (471353046352,471353046365) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (18529807/16777216:ℚ) (11705574052892,11705574052907) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (10830321/16777216:ℚ) (4997267517185,4997267517211) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (1752591/16777216:ℚ) (278669519006,278669519015) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw22,pw112,![pw213,pw214,pw215,pw216]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw164.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw164 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010001 : Fin 3 → ℚ := ![(2569981/4194304:ℚ), (13235571/16777216:ℚ), (-4059501/2097152:ℚ)]

private def mixed_0010001 : ℚ := (-508213/262144:ℚ)

private def form_0010001 : CornerBilinear := cornerBilinearOf 1 shift_0010001 mixed_0010001

private theorem check_0010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010001) (cross:=mixed_0010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010001) (ps:=profiles) box_0010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt42 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw171,pw121,pw18,pw165] (by decide +kernel) (gx:=gap4Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 true check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half true true

private def pw217 := cornerPower qLo qHi (7464773/33554432:ℚ) (923511310412,923511310430) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (42866875/33554432:ℚ) (14743327908535,14743327908576) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (24241989/33554432:ℚ) (5973548470684,5973548470708) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw0,pw95,![pw217,pw218,pw219,pw217]⟩

private def pw220 := cornerPower qLo qHi (11670359/33554432:ℚ) (1875133115266,1875133115290) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (38661289/33554432:ℚ) (12517485504726,12517485504748) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (20058967/33554432:ℚ) (4424394812672,4424394812699) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (3281751/33554432:ℚ) (251045071846,251045071855) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw22,pw95,![pw220,pw221,pw222,pw223]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw145.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw145 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw224 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.1)

private def shift_001001 : Fin 3 → ℚ := ![(271385/1048576:ℚ), (9354431/16777216:ℚ), (-2118931/2097152:ℚ)]

private def mixed_001001 : ℚ := (-548411/1048576:ℚ)

private def form_001001 : CornerBilinear := cornerBilinearOf 1 shift_001001 mixed_001001

private theorem check_001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001) (cross:=mixed_001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001) (ps:=profiles) box_001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt45 pt44 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw131,pw224,pw79,pw145] (by decide +kernel) (gx:=gap4Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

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

private def pw225 := cornerPower qLo qHi (21470379/33554432:ℚ) (4927874453654,4927874453680) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (45638485/33554432:ℚ) (16282511560178,16282511560235) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw225,pw226,pw225,pw225]⟩

private def pw227 := cornerPower qLo qHi (26130501/33554432:ℚ) (6727747084713,6727747084734) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (40978363/33554432:ℚ) (13727208053634,13727208053667) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (17741893/33554432:ℚ) (3642182719882,3642182719910) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw22,pw0,![pw227,pw228,pw229,pw229]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw104.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw104 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw230 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw231 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def shift_00110 : Fin 3 → ℚ := ![(221627/2097152:ℚ), (8313849/16777216:ℚ), (-3717571/4194304:ℚ)]

private def mixed_00110 : ℚ := (-56817/262144:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 1 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt47 pt46 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw57,pw230,pw30,pw231] (by decide +kernel) (gx:=gap4Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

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

private def pw232 := cornerPower qLo qHi (9822523/16777216:ℚ) (4280566266410,4280566266437) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (11148997/16777216:ℚ) (5232320775749,5232320775774) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (22405435/16777216:ℚ) (15817008983234,15817008983285) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw112,pw0,![pw232,pw232,pw233,pw234]⟩

private def pw235 := cornerPower qLo qHi (2780855/16777216:ℚ) (579256492905,579256492919) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (11169463/16777216:ℚ) (5247552307352,5247552307378) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (9802057/16777216:ℚ) (4266438766537,4266438766564) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (15363767/16777216:ℚ) (8697997372303,8697997372314) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw112,pw95,![pw235,pw236,pw237,pw238]⟩

private def pw239 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_01000 : Fin 3 → ℚ := ![(42069/2097152:ℚ), (259089/1048576:ℚ), (-89585/131072:ℚ)]

private def mixed_01000 : ℚ := (-4839/262144:ℚ)

private def form_01000 : CornerBilinear := cornerBilinearOf 1 shift_01000 mixed_01000

private theorem check_01000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01000) (cross:=mixed_01000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01000) (ps:=profiles) box_01000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt23 pt49 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw78,pw79,pw79,pw239] (by decide +kernel) (gx:=gap19Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_01001 : RayRectangle := box_0100.half true true

private def pw240 := cornerPower qLo qHi (6004325/33554432:ℚ) (654003674031,654003674046) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (27550107/33554432:ℚ) (7316191209190,7316191209208) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (14392933/33554432:ℚ) (2614368805960,2614368805987) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (19161499/33554432:ℚ) (4114776712427,4114776712454) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw112,pw181,![pw240,pw241,pw242,pw243]⟩

private def gap27Cap : ℚ := 4*(pw112.cert.values.hi)

private theorem gap27 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_uniform pw112 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw244 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def shift_01001 : Fin 3 → ℚ := ![(91739/2097152:ℚ), (6762065/16777216:ℚ), (-3116799/8388608:ℚ)]

private def mixed_01001 : ℚ := (15157/524288:ℚ)

private def form_01001 : CornerBilinear := cornerBilinearOf 1 shift_01001 mixed_01001

private theorem check_01001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01001) (cross:=mixed_01001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01001) (ps:=profiles) box_01001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt37 pt50 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw244,pw19,pw78,pw16] (by decide +kernel) (gx:=gap19Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_0100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_split box_0100 true check_01000 check_01001

private def box_0101 : RayRectangle := box_010.half false true

private def pw245 := cornerPower qLo qHi (15624447/33554432:ℚ) (2977688392637,2977688392665) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (17929985/33554432:ℚ) (3703572162223,3703572162251) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (49178879/33554432:ℚ) (18329445062541,18329445062618) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw181,pw0,![pw245,pw245,pw246,pw247]⟩

private def pw248 := cornerPower qLo qHi (5382113/16777216:ℚ) (1649672320242,1649672320265) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (11395103/16777216:ℚ) (5416561758314,5416561758339) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw181,pw181,![pw248,pw249,pw248,pw249]⟩

private def gap28Cap : ℚ := 4*(pw40.cert.values.hi)

private theorem gap28 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_uniform pw40 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap29Cap : ℚ := 4*(pw95.cert.values.hi)

private theorem gap29 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_uniform pw95 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw250 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw251 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_0101 : Fin 3 → ℚ := ![(-565597/4194304:ℚ), (3006495/8388608:ℚ), (-9611457/16777216:ℚ)]

private def mixed_0101 : ℚ := (-369651/2097152:ℚ)

private def form_0101 : CornerBilinear := cornerBilinearOf 1 shift_0101 mixed_0101

private theorem check_0101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101) (cross:=mixed_0101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101) (ps:=profiles) box_0101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt51 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw250,pw120,pw56,pw251] (by decide +kernel) (gx:=gap28Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private theorem check_010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def box_011000 : RayRectangle := box_01100.half true false

private def box_0110000 : RayRectangle := box_011000.half false false

private def box_01100000 : RayRectangle := box_0110000.half true false

private def pw252 := cornerPower qLo qHi (5183427/33554432:ℚ) (518065608047,518065608061) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (32565309/33554432:ℚ) (9536827043036,9536827043042) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (17766339/33554432:ℚ) (3650139979452,3650139979480) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (11593789/33554432:ℚ) (1855670976728,1855670976752) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw95,pw40,![pw252,pw253,pw254,pw255]⟩

private def pw256 := cornerPower qLo qHi (3928505/33554432:ℚ) (333865574115,333865574125) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (29625927/33554432:ℚ) (8208966585373,8208966585387) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (16511417/33554432:ℚ) (3250020933729,3250020933756) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (17043015/33554432:ℚ) (3417421440435,3417421440463) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw122,pw181,![pw256,pw257,pw258,pw259]⟩

private def pw260 := cornerPower qLo qHi (7290215/33554432:ℚ) (889517952599,889517952616) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (30458521/33554432:ℚ) (8577613312994,8577613313006) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (15678823/33554432:ℚ) (2994129931670,2994129931698) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (13681305/33554432:ℚ) (2412476875755,2412476875781) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw122,pw40,![pw260,pw261,pw262,pw263]⟩

private def shift_01100000 : Fin 3 → ℚ := ![(81073/1048576:ℚ), (7043693/16777216:ℚ), (-27811/32768:ℚ)]

private def mixed_01100000 : ℚ := (-85891/131072:ℚ)

private def form_01100000 : CornerBilinear := cornerBilinearOf 1 shift_01100000 mixed_01100000

private theorem check_01100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100000) (cross:=mixed_01100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100000) (ps:=profiles) box_01100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt54 pt55 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw165,pw20,pw94,pw166] (by decide +kernel) (gx:=gap16Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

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

private def pw264 := cornerPower qLo qHi (674029/2097152:ℚ) (1654590904931,1654590904954) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (1947411/2097152:ℚ) (8892177568318,8892177568328) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (936173/2097152:ℚ) (2785025437078,2785025437105) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (636691/2097152:ℚ) (1511690954938,1511690954960) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw122,pw112,![pw264,pw265,pw266,pw267]⟩

private def pw268 := cornerPower qLo qHi (6527417/16777216:ℚ) (2239749207604,2239749207629) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (14444103/16777216:ℚ) (7887347358350,7887347358366) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (6055495/16777216:ℚ) (1988578575222,1988578575247) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw112,pw112,![pw268,pw269,pw268,pw270]⟩

private def gap30Cap : ℚ := 4*(pw40.cert.values.hi)

private theorem gap30 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_uniform pw40 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw271 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_0110001 : Fin 3 → ℚ := ![(5333/524288:ℚ), (6621251/16777216:ℚ), (-3245305/4194304:ℚ)]

private def mixed_0110001 : ℚ := (-97275/262144:ℚ)

private def form_0110001 : CornerBilinear := cornerBilinearOf 1 shift_0110001 mixed_0110001

private theorem check_0110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110001) (cross:=mixed_0110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110001) (ps:=profiles) box_0110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt57 pt51 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw271,pw16,pw104,pw250] (by decide +kernel) (gx:=gap18Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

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

private def pw272 := cornerPower qLo qHi (10186527/16777216:ℚ) (4534699611529,4534699611556) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (14979297/16777216:ℚ) (8355543996277,8355543996291) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (5992223/16777216:ℚ) (1955746943135,1955746943160) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (2396385/16777216:ℚ) (457559795326,457559795338) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw112,pw95,![pw272,pw273,pw274,pw275]⟩

private def pw276 := cornerPower qLo qHi (25293075/33554432:ℚ) (6389231309701,6389231309723) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (25038573/33554432:ℚ) (6287635598612,6287635598634) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (8515859/33554432:ℚ) (1137943935889,1137943935909) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (8261357/33554432:ℚ) (1084515342904,1084515342924) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw181,pw95,![pw276,pw277,pw278,pw279]⟩

private def gap31Cap : ℚ := 4*(pw112.cert.values.hi)

private theorem gap31 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_uniform pw112 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01110 : Fin 3 → ℚ := ![(-565597/4194304:ℚ), (3006495/8388608:ℚ), (-6140241/8388608:ℚ)]

private def mixed_01110 : ℚ := (-20015/262144:ℚ)

private def form_01110 : CornerBilinear := cornerBilinearOf 1 shift_01110 mixed_01110

private theorem check_01110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01110) (cross:=mixed_01110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01110) (ps:=profiles) box_01110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt59 pt53 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw57,pw32,pw151,pw56] (by decide +kernel) (gx:=gap28Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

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

private def pw280 := cornerPower qLo qHi (10153299/8388608:ℚ) (13533831722840,13533831722871) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (6623917/8388608:ℚ) (6877370832837,6877370832858) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (1764691/8388608:ℚ) (845175188332,845175188349) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw181,pw0,![pw280,pw281,pw282,pw282]⟩

private def pw283 := cornerPower qLo qHi (7635663/33554432:ℚ) (957243956243,957243956261) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (9141553/33554432:ℚ) (1273281032044,1273281032065) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (57967311/33554432:ℚ) (23786076889474,23786076889615) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw95,pw0,![pw283,pw283,pw284,pw285]⟩

private def pw286 := cornerPower qLo qHi (6488549/4194304:ℚ) (19967830138958,19967830139054) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (1900059/4194304:ℚ) (2850642655456,2850642655483) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (197093/4194304:ℚ) (78557508646,78557508652) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw95,pw0,![pw286,pw287,pw288,pw288]⟩

private def gap32Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap32 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw289 := cornerPower (2-qHi) (2-qLo) (16/25:ℚ) (8309165726911,8309165726954) (by decide +kernel)

private def pw290 := cornerPower (2-qHi) (2-qLo) (4/7:ℚ) (7927387655248,7927387655298) (by decide +kernel)

private def shift_10 : Fin 3 → ℚ := ![(-626691/4194304:ℚ), (8565683/33554432:ℚ), (-22683211/33554432:ℚ)]

private def mixed_10 : ℚ := (-826603/4194304:ℚ)

private def form_10 : CornerBilinear := cornerBilinearOf 1 shift_10 mixed_10

private theorem check_10 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10) (cross:=mixed_10)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10) (ps:=profiles) box_10 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt61 pt62 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw289,pw79,pw94,pw290] (by decide +kernel) (gx:=gap31Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_11 : RayRectangle := box_1.half false true

private def pw291 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw292 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt64 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw291,pw291,pw291,pw292]⟩

private def pw293 := cornerPower qLo qHi (64790967/33554432:ℚ) (28374363479451,28374363479653) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (2317897/33554432:ℚ) (144678549821,144678549828) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw293,pw294,pw294,pw294]⟩

private def pw295 := cornerPower (2-qHi) (2-qLo) (16/31:ℚ) (7599480737076,7599480737133) (by decide +kernel)

private def pw296 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def pw297 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw298 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_11 : Fin 3 → ℚ := ![(-3767027/16777216:ℚ), (4912973/16777216:ℚ), (-5192179/8388608:ℚ)]

private def mixed_11 : ℚ := (-5220907/16777216:ℚ)

private def form_11 : CornerBilinear := cornerBilinearOf 1 shift_11 mixed_11

private theorem check_11 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11) (cross:=mixed_11)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11) (ps:=profiles) box_11 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt63 pt64 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw295,pw296,pw297,pw298] (by decide +kernel) (gx:=gap26Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 false check_10 check_11

private theorem check_root : AdaptiveCornerCheck 1 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(247/1980:ℚ), (689/1760:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(247/2000:ℚ), (6201/16000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (815/2112:ℚ), (15503/31680:ℚ), (0:ℚ)], ![(247/2000:ℚ), (489/1280:ℚ), (15503/32000:ℚ), (1/100:ℚ)], ![(755/6336:ℚ), (689/1760:ℚ), (15503/31680:ℚ), (0:ℚ)], ![(151/1280:ℚ), (6201/16000:ℚ), (15503/32000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (689/1760:ℚ), (247/1980:ℚ)], ![(994561061/2097152000:ℚ), (3297550333/8388608000:ℚ), (1112813423/8388608000:ℚ)], ![(15503/31680:ℚ), (815/2112:ℚ), (247/1980:ℚ)], ![(2011959821/4194304000:ℚ), (325176767/838860800:ℚ), (69557543/524288000:ℚ)], ![(15503/31680:ℚ), (689/1760:ℚ), (755/6336:ℚ)], ![(4019062717/8388608000:ℚ), (1651157849/4194304000:ℚ), (213445917/1677721600:ℚ)]]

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


end HlawkaExplicitHighZeroBox10010100Ray1
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox10000Ray0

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

private def pw4 := cornerPower qLo qHi (10909021/33554432:ℚ) (1684981658800,1684981658823) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (39422627/33554432:ℚ) (12910424167552,12910424167577) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (27686237/33554432:ℚ) (7373571316473,7373571316491) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (9148155/16777216:ℚ) (3824216421320,3824216421348) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (16017669/16777216:ℚ) (9292009251035,9292009251043) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (17536763/16777216:ℚ) (10726995409549,10726995409557) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (2238585/16777216:ℚ) (410733292397,410733292409) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (14538631/16777216:ℚ) (7969316350834,7969316350849) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (10627193/16777216:ℚ) (4849532019496,4849532019523) (by decide +kernel)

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

private def shift_0000 : Fin 3 → ℚ := ![(1347905/16777216:ℚ), (2301267/8388608:ℚ), (-2543011/4194304:ℚ)]

private def mixed_0000 : ℚ := (172255/2097152:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 0 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half true false

private def pw19 := cornerPower qLo qHi (4288565/33554432:ℚ) (383649326520,383649326531) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (37654475/33554432:ℚ) (12004770178965,12004770178983) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (29454389/33554432:ℚ) (8133759427166,8133759427181) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw19,pw20,pw21,pw19]⟩

private def pw22 := cornerPower qLo qHi (803751/33554432:ℚ) (27000065226,27000065230) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (25969575/33554432:ℚ) (6662195457591,6662195457612) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (24362073/33554432:ℚ) (6020515880440,6020515880464) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (15973465/33554432:ℚ) (3083799529986,3083799530013) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw22,pw23,pw24,pw25]⟩

private def pw26 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.1)

private def pw27 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw27.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw28 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw29 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.1)

private def pw30 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw31 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def shift_00010 : Fin 3 → ℚ := ![(6939763/16777216:ℚ), (4635827/8388608:ℚ), (126459/2097152:ℚ)]

private def mixed_00010 : ℚ := (1339535/2097152:ℚ)

private def form_00010 : CornerBilinear := cornerBilinearOf 0 shift_00010 mixed_00010

private theorem check_00010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010) (cross:=mixed_00010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010) (ps:=profiles) box_00010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt3 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw29,pw30,pw31] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_00011 : RayRectangle := box_0001.half true true

private def box_000110 : RayRectangle := box_00011.half false false

private def pw32 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw33 := cornerPower qLo qHi (380885/16777216:ℚ) (24799269848,24799269852) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (17158101/16777216:ℚ) (10362208175424,10362208175429) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (16396331/16777216:ℚ) (9642570482258,9642570482263) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw32,![pw33,pw34,pw35,pw33]⟩

private def pw36 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw37 := cornerPower qLo qHi (647665/16777216:ℚ) (57525763849,57525763854) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (16129551/16777216:ℚ) (9395089395171,9395089395178) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (13230577/16777216:ℚ) (6863177109676,6863177109696) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (4841969/16777216:ℚ) (1395079896737,1395079896759) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw36,pw13,![pw37,pw38,pw39,pw40]⟩

private def pw41 := cornerPower qLo qHi (1853941/16777216:ℚ) (304639948588,304639948598) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (14436853/16777216:ℚ) (7881073515696,7881073515711) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (14923275/16777216:ℚ) (8306069049953,8306069049966) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (2340363/16777216:ℚ) (440722225547,440722225560) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw36,pw32,![pw41,pw42,pw43,pw44]⟩

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw15.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap3Cap : ℚ := 4*(pw26.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw26 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw45 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def pw46 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.1)

private def pw47 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def pw48 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def shift_000110 : Fin 3 → ℚ := ![(2115499/8388608:ℚ), (19503/65536:ℚ), (-667539/4194304:ℚ)]

private def mixed_000110 : ℚ := (47123/1048576:ℚ)

private def form_000110 : CornerBilinear := cornerBilinearOf 0 shift_000110 mixed_000110

private theorem check_000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000110) (cross:=mixed_000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000110) (ps:=profiles) box_000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt6 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw46,pw47,pw48] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_000111 : RayRectangle := box_00011.half false true

private def pw49 := cornerPower qLo qHi (7011617/33554432:ℚ) (836245401310,836245401327) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (23788833/33554432:ℚ) (5797535896466,5797535896490) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (26542815/33554432:ℚ) (6896777302488,6896777302508) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (9765599/33554432:ℚ) (1413771619939,1413771619961) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw3,pw32,![pw49,pw50,pw51,pw52]⟩

private def gap4Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw53 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw54 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def shift_000111 : Fin 3 → ℚ := ![(3158129/16777216:ℚ), (890569/4194304:ℚ), (-2211435/2097152:ℚ)]

private def mixed_000111 : ℚ := (-602327/524288:ℚ)

private def form_000111 : CornerBilinear := cornerBilinearOf 0 shift_000111 mixed_000111

private theorem check_000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000111) (cross:=mixed_000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000111) (ps:=profiles) box_000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt8 pt5 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw54,pw30,pw14] (by decide +kernel) (gx:=gap4Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_00011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00011 :=
  adaptiveCornerCheck_split box_00011 false check_000110 check_000111

private theorem check_0001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_split box_0001 true check_00010 check_00011

private theorem check_000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half true false

private def box_00100 : RayRectangle := box_0010.half true false

private def box_001000 : RayRectangle := box_00100.half false false

private def box_0010000 : RayRectangle := box_001000.half true false

private def box_00100000 : RayRectangle := box_0010000.half false false

private def box_001000000 : RayRectangle := box_00100000.half true false

private def box_0010000000 : RayRectangle := box_001000000.half true false

private def pw55 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def pw56 := cornerPower qLo qHi (177333/4194304:ℚ) (66445722008,66445722013) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (4240565/4194304:ℚ) (10175376227446,10175376227450) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (4148043/4194304:ℚ) (9825751644581,9825751644586) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw0,pw55,![pw56,pw57,pw58,pw56]⟩

private def pw59 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw60 := cornerPower qLo qHi (520691/8388608:ℚ) (122117016831,122117016838) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (7860723/8388608:ℚ) (9021123272708,9021123272717) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (7867917/8388608:ℚ) (9034212191367,9034212191376) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (527885/8388608:ℚ) (124801951120,124801951127) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw59,pw32,![pw60,pw61,pw62,pw63]⟩

private def pw64 := cornerPower qLo qHi (706371/8388608:ℚ) (198019924977,198019924985) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (7784259/8388608:ℚ) (8882436482107,8882436482117) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (7944381/8388608:ℚ) (9173764680910,9173764680918) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (342205/8388608:ℚ) (62783782330,62783782336) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw59,pw55,![pw64,pw65,pw66,pw67]⟩

private def pw68 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw69 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw69.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw69 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw70 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.1)

private def gap6Cap : ℚ := 4*(pw70.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw70 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw71 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (HlawkaLower.criticalCornerPowers.2.1.2.1)

private def pw72 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.1)

private def shift_0010000000 : Fin 3 → ℚ := ![(2723747/8388608:ℚ), (388079/1048576:ℚ), (-409607/262144:ℚ)]

private def mixed_0010000000 : ℚ := (-42913/32768:ℚ)

private def form_0010000000 : CornerBilinear := cornerBilinearOf 0 shift_0010000000 mixed_0010000000

private theorem check_0010000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000000) (cross:=mixed_0010000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000000) (ps:=profiles) box_0010000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt10 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw72,pw47,pw71] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_0010000001 : RayRectangle := box_001000000.half true true

private def box_00100000010 : RayRectangle := box_0010000001.half false false

private theorem check_00100000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000010 :=
  adaptiveCornerCheck_omitted (r:=box_00100000010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100000011 : RayRectangle := box_0010000001.half false true

private def pw73 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw74 := cornerPower qLo qHi (525927/8388608:ℚ) (124069055565,124069055571) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (8128103/8388608:ℚ) (9512286039765,9512286039771) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (8124825/8388608:ℚ) (9506206476105,9506206476111) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (1639/8388608:ℚ) (13218987,13218990) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw73,pw55,![pw74,pw75,pw76,pw77]⟩

private def pw78 := cornerPower qLo qHi (2844211/33554432:ℚ) (200104144944,200104144952) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (32204339/33554432:ℚ) (9369823241818,9369823241826) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (32807373/33554432:ℚ) (9649427484830,9649427484835) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (747059/33554432:ℚ) (24044508576,24044508580) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw73,pw68,![pw78,pw79,pw80,pw81]⟩

private def pw82 := cornerPower qLo qHi (3591905/33554432:ℚ) (289676114308,289676114318) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (30854881/33554432:ℚ) (8755201199714,8755201199725) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (32059679/33554432:ℚ) (9303201934562,9303201934569) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (602399/33554432:ℚ) (17094972813,17094972817) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw59,pw68,![pw82,pw83,pw84,pw85]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw69.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw69 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw86 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.1)

private def gap8Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw86.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw86 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw87 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw88 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.1)

private def shift_00100000011 : Fin 3 → ℚ := ![(4976141/16777216:ℚ), (176359/524288:ℚ), (-604985/524288:ℚ)]

private def mixed_00100000011 : ℚ := (-12959/16384:ℚ)

private def form_00100000011 : CornerBilinear := cornerBilinearOf 0 shift_00100000011 mixed_00100000011

private theorem check_00100000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100000011) (cross:=mixed_00100000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100000011) (ps:=profiles) box_00100000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt14 pt12 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw87,pw47,pw47,pw88] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_0010000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000001 :=
  adaptiveCornerCheck_split box_0010000001 false check_00100000010 check_00100000011

private theorem check_001000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000 :=
  adaptiveCornerCheck_split box_001000000 true check_0010000000 check_0010000001

private def box_001000001 : RayRectangle := box_00100000.half true true

private def box_0010000010 : RayRectangle := box_001000001.half false false

private theorem check_0010000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000010 :=
  adaptiveCornerCheck_omitted (r:=box_0010000010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010000011 : RayRectangle := box_001000001.half false true

private def pw89 := cornerPower qLo qHi (137205/1048576:ℚ) (398211327595,398211327606) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (989173/1048576:ℚ) (9117097706772,9117097706781) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (1042443/1048576:ℚ) (9907456086616,9907456086619) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (71669/1048576:ℚ) (142263344912,142263344919) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw73,pw26,![pw89,pw90,pw91,pw92]⟩

private def pw93 := cornerPower qLo qHi (5175841/33554432:ℚ) (516864412735,516864412748) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (30341665/33554432:ℚ) (8525513064330,8525513064342) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (32572895/33554432:ℚ) (9540348400555,9540348400561) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (981537/33554432:ℚ) (37060905005,37060905009) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw59,pw26,![pw93,pw94,pw95,pw96]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw88.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw88 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000011 : Fin 3 → ℚ := ![(4827749/16777216:ℚ), (338469/1048576:ℚ), (-530789/524288:ℚ)]

private def mixed_0010000011 : ℚ := (-37587/65536:ℚ)

private def form_0010000011 : CornerBilinear := cornerBilinearOf 0 shift_0010000011 mixed_0010000011

private theorem check_0010000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000011) (cross:=mixed_0010000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000011) (ps:=profiles) box_0010000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt16 pt15 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw54,pw47,pw71] (by decide +kernel) (gx:=gap7Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_001000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000001 :=
  adaptiveCornerCheck_split box_001000001 false check_0010000010 check_0010000011

private theorem check_00100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000 :=
  adaptiveCornerCheck_split box_00100000 true check_001000000 check_001000001

private def box_00100001 : RayRectangle := box_0010000.half false true

private def pw97 := cornerPower qLo qHi (3398515/16777216:ℚ) (796046314465,796046314482) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (13884275/16777216:ℚ) (7408347242494,7408347242511) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (15475853/16777216:ℚ) (8798787198732,8798787198742) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (795789/16777216:ℚ) (79732123871,79732123877) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw36,pw26,![pw97,pw98,pw99,pw100]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw15.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap11Cap : ℚ := 4*(pw68.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw68 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw101 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def shift_00100001 : Fin 3 → ℚ := ![(1659313/8388608:ℚ), (236017/1048576:ℚ), (-484211/1048576:ℚ)]

private def mixed_00100001 : ℚ := (3929/262144:ℚ)

private def form_00100001 : CornerBilinear := cornerBilinearOf 0 shift_00100001 mixed_00100001

private theorem check_00100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100001) (cross:=mixed_00100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100001) (ps:=profiles) box_00100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt17 pt8 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw101,pw47,pw45] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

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

private def pw102 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw103 := cornerPower qLo qHi (6808939/33554432:ℚ) (798258063675,798258063691) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (29877611/33554432:ℚ) (8319773700846,8319773700859) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (33036949/33554432:ℚ) (9756668932970,9756668932974) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (2614635/33554432:ℚ) (175115476554,175115476562) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw59,pw102,![pw103,pw104,pw105,pw106]⟩

private def pw107 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw108 := cornerPower qLo qHi (747319/4194304:ℚ) (649559878577,649559878592) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (3630903/4194304:ℚ) (7956271884890,7956271884906) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (3971273/4194304:ℚ) (9170406429158,9170406429167) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (39113/4194304:ℚ) (6053257868,6053257871) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw107,pw26,![pw108,pw109,pw110,pw111]⟩

private def pw112 := cornerPower qLo qHi (7635581/33554432:ℚ) (957227663006,957227663024) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (28607101/33554432:ℚ) (7766048004722,7766048004738) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (32210307/33554432:ℚ) (9372575494812,9372575494819) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (1344125/33554432:ℚ) (60998011732,60998011737) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw107,pw102,![pw112,pw113,pw114,pw115]⟩

private def pw116 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def gap12Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw116.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw116 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap13Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw87.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw87 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010001100 : Fin 3 → ℚ := ![(4299685/16777216:ℚ), (293727/1048576:ℚ), (-229889/262144:ℚ)]

private def mixed_0010001100 : ℚ := (-23931/65536:ℚ)

private def form_0010001100 : CornerBilinear := cornerBilinearOf 0 shift_0010001100 mixed_0010001100

private theorem check_0010001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010001100) (cross:=mixed_0010001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010001100) (ps:=profiles) box_0010001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt19 pt20 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw30,pw47,pw71] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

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

private def pw117 := cornerPower qLo qHi (4661873/16777216:ℚ) (1313736042616,1313736042637) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (14099057/16777216:ℚ) (7590808799425,7590808799442) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (16309647/16777216:ℚ) (9561896866332,9561896866338) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (1516145/16777216:ℚ) (221478810912,221478810921) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw107,pw13,![pw117,pw118,pw119,pw120]⟩

private def pw121 := cornerPower qLo qHi (2545329/8388608:ℚ) (1510341141893,1510341141915) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (6739633/8388608:ℚ) (7068764705597,7068764705616) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (7940431/8388608:ℚ) (9166536309605,9166536309614) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (448177/8388608:ℚ) (96282371125,96282371131) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw36,pw13,![pw121,pw122,pw123,pw124]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw15.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap15Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw87.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw87 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001000111 : Fin 3 → ℚ := ![(62685/262144:ℚ), (134595/524288:ℚ), (-878119/1048576:ℚ)]

private def mixed_001000111 : ℚ := (-9773/32768:ℚ)

private def form_001000111 : CornerBilinear := cornerBilinearOf 0 shift_001000111 mixed_001000111

private theorem check_001000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000111) (cross:=mixed_001000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000111) (ps:=profiles) box_001000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt22 pt18 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw48,pw69,pw47,pw71] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_00100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100011 :=
  adaptiveCornerCheck_split box_00100011 false check_001000110 check_001000111

private theorem check_0010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_split box_0010001 false check_00100010 check_00100011

private theorem check_001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 true check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half false true

private def pw125 := cornerPower qLo qHi (108123/262144:ℚ) (2456907550431,2456907550457) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (173659/262144:ℚ) (5206443311522,5206443311548) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (219557/262144:ℚ) (7550393086880,7550393086897) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (22949/262144:ℚ) (210602954051,210602954060) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw125,pw126,pw127,pw128]⟩

private def gap16Cap : ℚ := 4*(pw26.cert.values.hi)

private theorem gap16 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_uniform pw26 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw129 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def shift_001001 : Fin 3 → ℚ := ![(3158129/16777216:ℚ), (890569/4194304:ℚ), (-3343209/4194304:ℚ)]

private def mixed_001001 : ℚ := (-354693/1048576:ℚ)

private def form_001001 : CornerBilinear := cornerBilinearOf 0 shift_001001 mixed_001001

private theorem check_001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001) (cross:=mixed_001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001) (ps:=profiles) box_001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt23 pt9 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw69,pw54,pw48] (by decide +kernel) (gx:=gap4Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_00100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 false check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half true true

private def box_001010 : RayRectangle := box_00101.half false false

private def box_0010100 : RayRectangle := box_001010.half false false

private def box_00101000 : RayRectangle := box_0010100.half true false

private theorem check_00101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101000 :=
  adaptiveCornerCheck_omitted (r:=box_00101000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(1111111111109,1111111111128),
    (2962962962958,2962962963027),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00101001 : RayRectangle := box_0010100.half true true

private theorem check_00101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101001 :=
  adaptiveCornerCheck_omitted (r:=box_00101001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010100 :=
  adaptiveCornerCheck_split box_0010100 true check_00101000 check_00101001

private def box_0010101 : RayRectangle := box_001010.half false true

private def box_00101010 : RayRectangle := box_0010101.half true false

private def box_001010100 : RayRectangle := box_00101010.half false false

private theorem check_001010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010100 :=
  adaptiveCornerCheck_omitted (r:=box_001010100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(527515193131,527515193144),
    (1975308641971,1975308642033),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001010101 : RayRectangle := box_00101010.half false true

private def pw130 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw131 := cornerPower qLo qHi (12769447/33554432:ℚ) (2162643419872,2162643419897) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (27449511/33554432:ℚ) (7273895416498,7273895416516) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (33367897/33554432:ℚ) (9912032516449,9912032516452) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (6477991/33554432:ℚ) (737642867233,737642867249) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw107,pw130,![pw131,pw132,pw133,pw134]⟩

private def pw135 := cornerPower qLo qHi (13655347/33554432:ℚ) (2405226095911,2405226095937) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (26238259/33554432:ℚ) (6771773532124,6771773532145) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (32481997/33554432:ℚ) (9498185892010,9498185892016) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (5266739/33554432:ℚ) (531325093206,531325093219) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw36,pw130,![pw135,pw136,pw137,pw138]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw27.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001010101 : Fin 3 → ℚ := ![(1966521/8388608:ℚ), (123833/524288:ℚ), (-1716839/2097152:ℚ)]

private def mixed_001010101 : ℚ := (-14165/65536:ℚ)

private def form_001010101 : CornerBilinear := cornerBilinearOf 0 shift_001010101 mixed_001010101

private theorem check_001010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001010101) (cross:=mixed_001010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001010101) (ps:=profiles) box_001010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt25 pt23 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw17,pw47,pw53] (by decide +kernel) (gx:=gap14Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_00101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101010 :=
  adaptiveCornerCheck_split box_00101010 false check_001010100 check_001010101

private def box_00101011 : RayRectangle := box_0010101.half true true

private theorem check_00101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101011 :=
  adaptiveCornerCheck_omitted (r:=box_00101011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(1111111111109,1111111111128),
    (2962962962958,2962962963027),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010101 :=
  adaptiveCornerCheck_split box_0010101 true check_00101010 check_00101011

private theorem check_001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_split box_001010 false check_0010100 check_0010101

private def box_001011 : RayRectangle := box_00101.half false true

private def box_0010110 : RayRectangle := box_001011.half false false

private def box_00101100 : RayRectangle := box_0010110.half true false

private def pw139 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw140 := cornerPower qLo qHi (2982421/8388608:ℚ) (1941601654564,1941601654589) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (6128149/8388608:ℚ) (6079580140581,6079580140605) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (7503339/8388608:ℚ) (8379764527428,8379764527441) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (163307/8388608:ℚ) (19436956678,19436956682) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw139,pw13,![pw140,pw141,pw142,pw143]⟩

private def pw144 := cornerPower qLo qHi (3863925/8388608:ℚ) (2926877884641,2926877884669) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (5961077/8388608:ℚ) (5818978752485,5818978752509) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (7670411/8388608:ℚ) (8677417682212,8677417682223) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (718197/8388608:ℚ) (203300113658,203300113667) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw139,pw130,![pw144,pw145,pw146,pw147]⟩

private def pw148 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def gap18Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw148.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw148 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw149 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def pw150 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def shift_00101100 : Fin 3 → ℚ := ![(1838787/8388608:ℚ), (226377/1048576:ℚ), (-1688789/2097152:ℚ)]

private def mixed_00101100 : ℚ := (-51985/262144:ℚ)

private def form_00101100 : CornerBilinear := cornerBilinearOf 0 shift_00101100 mixed_00101100

private theorem check_00101100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00101100) (cross:=mixed_00101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00101100) (ps:=profiles) box_00101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt26 pt27 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw149,pw116,pw54,pw150] (by decide +kernel) (gx:=gap18Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_00101101 : RayRectangle := box_0010110.half true true

private theorem check_00101101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101101 :=
  adaptiveCornerCheck_omitted (r:=box_00101101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(370370370368,370370370380),
    (0,0),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010110 :=
  adaptiveCornerCheck_split box_0010110 true check_00101100 check_00101101

private def box_0010111 : RayRectangle := box_001011.half false true

private def pw151 := cornerPower qLo qHi (19034839/33554432:ℚ) (4071750408036,4071750408063) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (23229143/33554432:ℚ) (5582837838342,5582837838367) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (31296809/33554432:ℚ) (8954784737752,8954784737762) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (6451927/33554432:ℚ) (732944421597,732944421613) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw139,pw3,![pw151,pw152,pw153,pw154]⟩

private def pw155 := cornerPower qLo qHi (20912427/33554432:ℚ) (4726450961340,4726450961367) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (29419221/33554432:ℚ) (8118372345723,8118372345738) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (4135211/33554432:ℚ) (362134025302,362134025313) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw155,pw155,pw156,pw157]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap20Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw27.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010111 : Fin 3 → ℚ := ![(2240027/16777216:ℚ), (38655/524288:ℚ), (-2748491/4194304:ℚ)]

private def mixed_0010111 : ℚ := (4059/65536:ℚ)

private def form_0010111 : CornerBilinear := cornerBilinearOf 0 shift_0010111 mixed_0010111

private theorem check_0010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010111) (cross:=mixed_0010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010111) (ps:=profiles) box_0010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt29 pt24 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw148,pw15,pw101,pw53] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_split box_001011 false check_0010110 check_0010111

private theorem check_00101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_split box_00101 false check_001010 check_001011

private theorem check_0010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 true check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def box_001100 : RayRectangle := box_00110.half false false

private def box_0011000 : RayRectangle := box_001100.half true false

private def box_00110000 : RayRectangle := box_0011000.half false false

private def pw158 := cornerPower qLo qHi (14826079/33554432:ℚ) (2740163170847,2740163170874) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (31603295/33554432:ℚ) (9094172675343,9094172675352) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (35505569/33554432:ℚ) (10937181450171,10937181450180) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw158,pw159,pw160,pw158]⟩

private def pw161 := cornerPower qLo qHi (2739117/4194304:ℚ) (5089835716951,5089835716977) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (3787693/4194304:ℚ) (8507652144168,8507652144181) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (4600915/4194304:ℚ) (11579521596454,11579521596469) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw0,pw36,![pw161,pw162,pw163,pw161]⟩

private def pw164 := cornerPower qLo qHi (3919343/8388608:ℚ) (2993690762511,2993690762539) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (7589359/8388608:ℚ) (8532537725041,8532537725053) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (8663569/8388608:ℚ) (10524475756848,10524475756854) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (3395055/8388608:ℚ) (2384286501201,2384286501227) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw73,pw3,![pw164,pw165,pw166,pw167]⟩

private def pw168 := cornerPower qLo qHi (5699991/8388608:ℚ) (5420238047224,5420238047249) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (7272855/8388608:ℚ) (7975467415559,7975467415574) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (8980073/8388608:ℚ) (11140353909608,11140353909619) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (5175703/8388608:ℚ) (4651583137537,4651583137564) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw73,pw36,![pw168,pw169,pw170,pw171]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw101.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw101 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap22Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw172 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def shift_00110000 : Fin 3 → ℚ := ![(3647683/16777216:ℚ), (268753/1048576:ℚ), (-3464313/4194304:ℚ)]

private def mixed_00110000 : ℚ := (-35735/262144:ℚ)

private def form_00110000 : CornerBilinear := cornerBilinearOf 0 shift_00110000 mixed_00110000

private theorem check_00110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110000) (cross:=mixed_00110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110000) (ps:=profiles) box_00110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt32 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw172,pw54,pw46,pw31] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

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

private def pw173 := cornerPower qLo qHi (29146001/33554432:ℚ) (7999196987085,7999196987100) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (37962863/33554432:ℚ) (12160973984414,12160973984433) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw173,pw173,pw174,pw173]⟩

private def pw175 := cornerPower qLo qHi (23693885/33554432:ℚ) (5760903311996,5760903312020) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (27888189/33554432:ℚ) (7459000396665,7459000396682) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (35026371/33554432:ℚ) (10704146021980,10704146021988) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (19499581/33554432:ℚ) (4230437949118,4230437949145) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw59,pw36,![pw175,pw176,pw177,pw178]⟩

private def pw179 := cornerPower qLo qHi (1939391/2097152:ℚ) (8834205321026,8834205321036) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (1677247/2097152:ℚ) (7017889336312,7017889336332) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (2254913/2097152:ℚ) (11218276265205,11218276265217) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw59,pw0,![pw179,pw180,pw181,pw180]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw15.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw182 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0011001 : Fin 3 → ℚ := ![(4795227/16777216:ℚ), (626121/2097152:ℚ), (-3865209/4194304:ℚ)]

private def mixed_0011001 : ℚ := (-51653/262144:ℚ)

private def form_0011001 : CornerBilinear := cornerBilinearOf 0 shift_0011001 mixed_0011001

private theorem check_0011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011001) (cross:=mixed_0011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011001) (ps:=profiles) box_0011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt35 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw30,pw182,pw69] (by decide +kernel) (gx:=gap5Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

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

private def box_0011110 : RayRectangle := box_001111.half true false

private theorem check_0011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011110 :=
  adaptiveCornerCheck_omitted (r:=box_0011110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(704262036380,704262036395),
    (0,0),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0011111 : RayRectangle := box_001111.half true true

private theorem check_0011111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111 :=
  adaptiveCornerCheck_omitted (r:=box_0011111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(2697513854924,2697513854951),
    (4444444444440,4444444444509),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_split box_001111 true check_0011110 check_0011111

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

private def pw183 := cornerPower qLo qHi (1504527/4194304:ℚ) (1969154198766,1969154198790) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (2689777/4194304:ℚ) (4945287938223,4945287938249) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (5698831/4194304:ℚ) (16255469490865,16255469490921) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw32,pw0,![pw183,pw184,pw183,pw185]⟩

private def pw186 := cornerPower qLo qHi (14251645/33554432:ℚ) (2573809417204,2573809417230) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (19302787/33554432:ℚ) (4162968796816,4162968796844) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw32,pw32,![pw186,pw186,pw187,pw187]⟩

private def gap24Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap24 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap25Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap25 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw188 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def pw189 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_010 : Fin 3 → ℚ := ![(2525571/16777216:ℚ), (287145/2097152:ℚ), (-9510645/16777216:ℚ)]

private def mixed_010 : ℚ := (-489967/4194304:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 0 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt9 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw188,pw54,pw116,pw189] (by decide +kernel) (gx:=gap24Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw190 := cornerPower qLo qHi (1317115/4194304:ℚ) (1594800901417,1594800901440) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (2365691/4194304:ℚ) (4034751905056,4034751905084) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (2877189/4194304:ℚ) (5502437137174,5502437137199) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (1828613/4194304:ℚ) (2682629084258,2682629084284) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw13,pw32,![pw190,pw191,pw192,pw193]⟩

private def pw194 := cornerPower qLo qHi (12388489/16777216:ℚ) (6183836122399,6183836122422) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (8194185/16777216:ℚ) (3211717014365,3211717014392) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (12777335/16777216:ℚ) (6494283545940,6494283545961) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (194423/16777216:ℚ) (8541941091,8541941095) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw194,pw195,pw196,pw197]⟩

private def gap26Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap26 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw198 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def shift_01100 : Fin 3 → ℚ := ![(2714993/16777216:ℚ), (669001/4194304:ℚ), (-3095349/4194304:ℚ)]

private def mixed_01100 : ℚ := (-21203/131072:ℚ)

private def form_01100 : CornerBilinear := cornerBilinearOf 0 shift_01100 mixed_01100

private theorem check_01100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100) (cross:=mixed_01100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100) (ps:=profiles) box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt30 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw198,pw30,pw129] (by decide +kernel) (gx:=gap1Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_01101 : RayRectangle := box_0110.half true true

private def pw199 := cornerPower qLo qHi (35691279/33554432:ℚ) (11027989975289,11027989975300) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (18914063/33554432:ℚ) (4030878571324,4030878571352) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (31417585/33554432:ℚ) (9009618036710,9009618036719) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw199,pw200,pw201,pw200]⟩

private def pw202 := cornerPower qLo qHi (39787445/33554432:ℚ) (13100296895466,13100296895493) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (14621621/33554432:ℚ) (2680512600729,2680512600756) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (27321419/33554432:ℚ) (7220169986215,7220169986234) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw202,pw203,pw204,pw203]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw205 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_01101 : Fin 3 → ℚ := ![(3377769/16777216:ℚ), (70171/524288:ℚ), (-3426737/4194304:ℚ)]

private def mixed_01101 : ℚ := (-231615/2097152:ℚ)

private def form_01101 : CornerBilinear := cornerBilinearOf 0 shift_01101 mixed_01101

private theorem check_01101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101) (cross:=mixed_01101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101) (ps:=profiles) box_01101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt42 pt41 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw148,pw101,pw205] (by decide +kernel) (gx:=gap1Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_0110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw206 := cornerPower qLo qHi (11011661/8388608:ℚ) (15391601734326,15391601734373) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (2623053/8388608:ℚ) (1584089225741,1584089225763) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (5765555/8388608:ℚ) (5519386271893,5519386271918) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw32,pw0,![pw206,pw207,pw208,pw207]⟩

private def gap28Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap28 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw209 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_0111 : Fin 3 → ℚ := ![(2525571/16777216:ℚ), (479579/4194304:ℚ), (-13017783/16777216:ℚ)]

private def mixed_0111 : ℚ := (-272237/2097152:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 0 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt43 pt39 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw209,pw205,pw17,pw205] (by decide +kernel) (gx:=gap3Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private theorem check_011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw210 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw211 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt45 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw210,pw210,pw210,pw211]⟩

private def pw212 := cornerPower qLo qHi (64790967/33554432:ℚ) (28374363479451,28374363479653) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (2317897/33554432:ℚ) (144678549821,144678549828) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw212,pw213,pw213,pw213]⟩

private def gap29Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap29 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw214 := cornerPower (2-qHi) (2-qLo) (16/31:ℚ) (7599480737076,7599480737133) (by decide +kernel)

private def pw215 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(386001/8388608:ℚ), (46743/2097152:ℚ), (-5632107/8388608:ℚ)]

private def mixed_1 : ℚ := (-4341051/16777216:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 0 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt44 pt45 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw214,pw31,pw172,pw215] (by decide +kernel) (gx:=gap28Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(247/1980:ℚ), (17/40:ℚ), (1783/3960:ℚ), (0:ℚ)], ![(247/2000:ℚ), (1683/4000:ℚ), (1783/4000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (437/1056:ℚ), (7309/15840:ℚ), (0:ℚ)], ![(247/2000:ℚ), (1311/3200:ℚ), (7309/16000:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (17/40:ℚ), (7309/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (1683/4000:ℚ), (7309/16000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(1783/3960:ℚ), (17/40:ℚ), (247/1980:ℚ)], ![(170345979231779/383328000000000:ℚ), (44187095355767/104544000000000:ℚ), (76444006695613/574992000000000:ℚ)], ![(7309/15840:ℚ), (437/1056:ℚ), (247/1980:ℚ)], ![(3712212857659777/8177664000000000:ℚ), (6079322645168339/14719795200000000:ℚ), (1224055881902539/9199872000000000:ℚ)], ![(7309/15840:ℚ), (17/40:ℚ), (1799/15840:ℚ)], ![(3717428963605781/8177664000000000:ℚ), (708233506412633/1672704000000000:ℚ), (8979841045392119/73598976000000000:ℚ)]]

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


end HlawkaExplicitHighZeroBox10000Ray0
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(607/7920:ℚ), (911/1980:ℚ), (1223/2640:ℚ), (0:ℚ)], ![(607/8000:ℚ), (911/2000:ℚ), (3669/8000:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (223/495:ℚ), (749/1584:ℚ), (0:ℚ)], ![(607/8000:ℚ), (223/500:ℚ), (749/1600:ℚ), (1/100:ℚ)], ![(59/880:ℚ), (911/1980:ℚ), (749/1584:ℚ), (0:ℚ)], ![(531/8000:ℚ), (911/2000:ℚ), (749/1600:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(1223/2640:ℚ), (911/1980:ℚ), (607/7920:ℚ)], ![(3836451009/8388608000:ℚ), (3833388159/8388608000:ℚ), (11230763/131072000:ℚ)], ![(749/1584:ℚ), (223/495:ℚ), (607/7920:ℚ)], ![(783258211/1677721600:ℚ), (3753548233/8388608000:ℚ), (89846089/1048576000:ℚ)], ![(749/1584:ℚ), (911/1980:ℚ), (59/880:ℚ)], ![(391578927/838860800:ℚ), (3833614649/8388608000:ℚ), (639204081/8388608000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(247/1980:ℚ), (689/1760:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(247/2000:ℚ), (6201/16000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (815/2112:ℚ), (15503/31680:ℚ), (0:ℚ)], ![(247/2000:ℚ), (489/1280:ℚ), (15503/32000:ℚ), (1/100:ℚ)], ![(755/6336:ℚ), (689/1760:ℚ), (15503/31680:ℚ), (0:ℚ)], ![(151/1280:ℚ), (6201/16000:ℚ), (15503/32000:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (689/1760:ℚ), (247/1980:ℚ)], ![(994561061/2097152000:ℚ), (3297550333/8388608000:ℚ), (1112813423/8388608000:ℚ)], ![(15503/31680:ℚ), (815/2112:ℚ), (247/1980:ℚ)], ![(2011959821/4194304000:ℚ), (325176767/838860800:ℚ), (69557543/524288000:ℚ)], ![(15503/31680:ℚ), (689/1760:ℚ), (755/6336:ℚ)], ![(4019062717/8388608000:ℚ), (1651157849/4194304000:ℚ), (213445917/1677721600:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(247/1980:ℚ), (17/40:ℚ), (1783/3960:ℚ), (0:ℚ)], ![(247/2000:ℚ), (1683/4000:ℚ), (1783/4000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (437/1056:ℚ), (7309/15840:ℚ), (0:ℚ)], ![(247/2000:ℚ), (1311/3200:ℚ), (7309/16000:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (17/40:ℚ), (7309/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (1683/4000:ℚ), (7309/16000:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(1783/3960:ℚ), (17/40:ℚ), (247/1980:ℚ)], ![(170345979231779/383328000000000:ℚ), (44187095355767/104544000000000:ℚ), (76444006695613/574992000000000:ℚ)], ![(7309/15840:ℚ), (437/1056:ℚ), (247/1980:ℚ)], ![(3712212857659777/8177664000000000:ℚ), (6079322645168339/14719795200000000:ℚ), (1224055881902539/9199872000000000:ℚ)], ![(7309/15840:ℚ), (17/40:ℚ), (1799/15840:ℚ)], ![(3717428963605781/8177664000000000:ℚ), (708233506412633/1672704000000000:ℚ), (8979841045392119/73598976000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  refine ⟨?_,?_,?_⟩
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox10101000Ray1.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox10010100Ray1.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox10000Ray0.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj

#print axioms solution

