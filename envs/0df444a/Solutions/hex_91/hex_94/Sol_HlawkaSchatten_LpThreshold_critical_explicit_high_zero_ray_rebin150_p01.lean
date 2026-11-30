-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p01
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:57:56.700783+00:00
-- url     : https://prove2.me/submissions/6e7e55d7-d932-43e4-a6d2-f60492715df1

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

namespace HlawkaExplicitHighZeroBox10101111Ray1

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

private def pw1 := cornerPower qLo qHi (4080251/4194304:ℚ) (9572452165432,9572452165438) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (4308357/4194304:ℚ) (10434403606379,10434403606385) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw4 := cornerPower qLo qHi (6198651/8388608:ℚ) (6190809974585,6190809974608) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (8295803/8388608:ℚ) (9825220401079,9825220401083) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (8481413/8388608:ℚ) (10175914381258,10175914381262) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw8 := cornerPower qLo qHi (15300941/16777216:ℚ) (8641690691188,8641690691199) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (16156339/16777216:ℚ) (9419832191544,9419832191551) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (17398093/16777216:ℚ) (10592866164176,10592866164183) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (11378271/16777216:ℚ) (5403886043773,5403886043798) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (15572575/16777216:ℚ) (8886105433305,8886105433315) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (15884705/16777216:ℚ) (9170052329334,9170052329342) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (13475423/16777216:ℚ) (7065570738483,7065570738502) (by decide +kernel)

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

private def pw19 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def pw20 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.1)

private def pw21 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def shift_0000000 : Fin 3 → ℚ := ![(32641/1048576:ℚ), (221831/2097152:ℚ), (-909147/1048576:ℚ)]

private def mixed_0000000 : ℚ := (129/32768:ℚ)

private def form_0000000 : CornerBilinear := cornerBilinearOf 1 shift_0000000 mixed_0000000

private theorem check_0000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000000) (cross:=mixed_0000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000000) (ps:=profiles) box_0000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw19,pw20,pw21] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_0000001 : RayRectangle := box_000000.half true true

private def box_00000010 : RayRectangle := box_0000001.half false false

private def box_000000100 : RayRectangle := box_00000010.half true false

private def pw22 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw23 := cornerPower qLo qHi (2611951/4194304:ℚ) (4720427478219,4720427478246) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (4184815/4194304:ℚ) (9964166273270,9964166273273) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (4203793/4194304:ℚ) (10035881180223,10035881180226) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw22,![pw23,pw24,pw25,pw23]⟩

private def pw26 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw27 := cornerPower qLo qHi (23775535/33554432:ℚ) (5792400137754,5792400137778) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (32164143/33554432:ℚ) (9351293889593,9351293889600) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (32847569/33554432:ℚ) (9668172573341,9668172573346) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (25872687/33554432:ℚ) (6622843430771,6622843430792) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw26,pw3,![pw27,pw28,pw29,pw30]⟩

private def pw31 := cornerPower qLo qHi (2484767/4194304:ℚ) (4361344226476,4361344226503) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (4057631/4194304:ℚ) (9488478595532,9488478595538) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (4068833/4194304:ℚ) (9530030314262,9530030314268) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (2746911/4194304:ℚ) (5112809563658,5112809563684) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw26,pw22,![pw31,pw32,pw33,pw34]⟩

private def pw35 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def pw36 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw36.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw36 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw37 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw37.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw37 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw38 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def shift_000000100 : Fin 3 → ℚ := ![(39089/1048576:ℚ), (506513/4194304:ℚ), (-444073/524288:ℚ)]

private def mixed_000000100 : ℚ := (1597/131072:ℚ)

private def form_000000100 : CornerBilinear := cornerBilinearOf 1 shift_000000100 mixed_000000100

private theorem check_000000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000100) (cross:=mixed_000000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000100) (ps:=profiles) box_000000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw19,pw20,pw38] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_000000101 : RayRectangle := box_00000010.half true true

private def box_0000001010 : RayRectangle := box_000000101.half false false

private def box_00000010100 : RayRectangle := box_0000001010.half false false

private def box_000000101000 : RayRectangle := box_00000010100.half true false

private def box_0000001010000 : RayRectangle := box_000000101000.half false false

private theorem check_0000001010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001010000 :=
  adaptiveCornerCheck_omitted (r:=box_0000001010000) (main:=1) ![⟨(9938158176039,9938158176042),
    (10000000000000,10000000000000),
    (9954225439315,9954225439319)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4376936354876,4376936354903),
    (7596218781107,7596218781148),
    (7142184228789,7142184228836)⟩,⟨(4422664096411,4422664096438),
    (7651619333699,7651619333740),
    (7142184228789,7142184228836)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0000001010001 : RayRectangle := box_000000101000.half false true

private def pw39 := cornerPower qLo qHi (127/128:ℚ) (9876458053070,9876458053074) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (20768413/33554432:ℚ) (4674966288613,4674966288640) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (33351325/33554432:ℚ) (9904231257321,9904231257325) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (33495395/33554432:ℚ) (9972127894377,9972127894381) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (21030557/33554432:ℚ) (4768837337678,4768837337705) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw39,pw22,![pw40,pw41,pw42,pw43]⟩

private def pw44 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.1)

private def pw45 := cornerPower qLo qHi (18826961/33554432:ℚ) (4001496914935,4001496914962) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (33507025/33554432:ℚ) (9977616291676,9977616291679) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (33339695/33554432:ℚ) (9898757795574,9898757795578) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (19089105/33554432:ℚ) (4090164087391,4090164087418) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw39,pw44,![pw45,pw46,pw47,pw48]⟩

private def pw49 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (20641221/33554432:ℚ) (4629668742734,4629668742761) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (33224133/33554432:ℚ) (9844431211980,9844431211984) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (33360443/33554432:ℚ) (9908523269876,9908523269879) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (21165509/33554432:ℚ) (4817430332534,4817430332560) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw49,pw22,![pw50,pw51,pw52,pw53]⟩

private def pw54 := cornerPower qLo qHi (1168745/2097152:ℚ) (3958785261957,3958785261984) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (2086249/2097152:ℚ) (9917723894082,9917723894086) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (2075287/2097152:ℚ) (9835255748175,9835255748180) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (1201513/2097152:ℚ) (4136140634010,4136140634037) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw49,pw44,![pw54,pw55,pw56,pw57]⟩

private def pw58 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw59 := cornerPower (2-qHi) (2-qLo) (64/63:ℚ) (10065575659940,10065575659944) (by decide +kernel)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-127/128:ℚ) (-63/64:ℚ) pw59.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-127/128:ℚ):ℝ) ((-63/64:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw59 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw60 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-9/16:ℚ) pw60.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-9/16:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw60 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw61 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def shift_0000001010001 : Fin 3 → ℚ := ![(2695/65536:ℚ), (2169495/16777216:ℚ), (-873699/1048576:ℚ)]

private def mixed_0000001010001 : ℚ := (151/8192:ℚ)

private def form_0000001010001 : CornerBilinear := cornerBilinearOf 1 shift_0000001010001 mixed_0000001010001

private theorem check_0000001010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000001010001) (cross:=mixed_0000001010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000001010001) (ps:=profiles) box_0000001010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt8 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw19,pw19,pw61] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_000000101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101000 :=
  adaptiveCornerCheck_split box_000000101000 false check_0000001010000 check_0000001010001

private def box_000000101001 : RayRectangle := box_00000010100.half true true

private theorem check_000000101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101001 :=
  adaptiveCornerCheck_omitted (r:=box_000000101001) (main:=1) ![⟨(9876458053070,9876458053074),
    (10000000000000,10000000000000),
    (9908301040253,9908301040258)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3669518874201,3669518874229),
    (7142184228789,7142184228836),
    (6666666666663,6666666666715)⟩,⟨(3755416155714,3755416155741),
    (7257576926331,7257576926376),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00000010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010100 :=
  adaptiveCornerCheck_split box_00000010100 true check_000000101000 check_000000101001

private def box_00000010101 : RayRectangle := box_0000001010.half false true

private def box_000000101010 : RayRectangle := box_00000010101.half true false

private def pw62 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (10193423/16777216:ℚ) (4539566199765,4539566199792) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (16484879/16777216:ℚ) (9725236844284,9725236844289) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (16545265/16777216:ℚ) (9781761053167,9781761053172) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (10717711/16777216:ℚ) (4915163850434,4915163850461) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw62,pw22,![pw63,pw64,pw65,pw66]⟩

private def pw67 := cornerPower qLo qHi (18445851/33554432:ℚ) (3873874968859,3873874968887) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (33125915/33554432:ℚ) (9798344977495,9798344977499) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (32934373/33554432:ℚ) (9708698720092,9708698720096) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (19494427/33554432:ℚ) (4228665842370,4228665842398) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw62,pw44,![pw67,pw68,pw69,pw70]⟩

private def pw71 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.1)

private def pw72 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def gap6Cap : ℚ := cornerBlendUpper qHi (-63/64:ℚ) (-31/32:ℚ) pw72.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-63/64:ℚ):ℝ) ((-31/32:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw72 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000000101010 : Fin 3 → ℚ := ![(10829/262144:ℚ), (1086291/8388608:ℚ), (-873447/1048576:ℚ)]

private def mixed_000000101010 : ℚ := (153/8192:ℚ)

private def form_000000101010 : CornerBilinear := cornerBilinearOf 1 shift_000000101010 mixed_000000101010

private theorem check_000000101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000101010) (cross:=mixed_000000101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000101010) (ps:=profiles) box_000000101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt10 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw19,pw19,pw61] (by decide +kernel) (gx:=gap6Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_000000101011 : RayRectangle := box_00000010101.half true true

private def box_0000001010110 : RayRectangle := box_000000101011.half false false

private def box_00000010101100 : RayRectangle := box_0000001010110.half true false

private def pw73 := cornerPower qLo qHi (17/32:ℚ) (3669518874201,3669518874229) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (17731583/33554432:ℚ) (3638828700221,3638828700249) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (33460223/33554432:ℚ) (9955536405083,9955536405086) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (33124353/33554432:ℚ) (9797612694626,9797612694631) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (18255871/33554432:ℚ) (3810828368268,3810828368295) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw49,pw73,![pw74,pw75,pw76,pw77]⟩

private def pw78 := cornerPower qLo qHi (125/128:ℚ) (9631079216065,9631079216070) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (18572883/33554432:ℚ) (3916244347679,3916244347707) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (33252947/33554432:ℚ) (9857966566967,9857966566971) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (33069485/33554432:ℚ) (9771902789054,9771902789059) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (19359315/33554432:ℚ) (4182307948721,4182307948748) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw78,pw44,![pw79,pw80,pw81,pw82]⟩

private def pw83 := cornerPower qLo qHi (550145/1048576:ℚ) (3597625531485,3597625531513) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (1041665/1048576:ℚ) (9895739162783,9895739162786) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (1030911/1048576:ℚ) (9734305554345,9734305554350) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (574721/1048576:ℚ) (3855656895233,3855656895261) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw78,pw73,![pw83,pw84,pw85,pw86]⟩

private def pw87 := cornerPower (2-qHi) (2-qLo) (128/125:ℚ) (10098918520065,10098918520070) (by decide +kernel)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-63/64:ℚ) (-125/128:ℚ) pw87.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-63/64:ℚ):ℝ) ((-125/128:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw87 (B:=(125/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw88 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.1)

private def pw89 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap8Cap : ℚ := cornerBlendUpper qHi (-9/16:ℚ) (-17/32:ℚ) pw89.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-9/16:ℚ):ℝ) ((-17/32:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw89 (B:=(17/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw90 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_00000010101100 : Fin 3 → ℚ := ![(5727/131072:ℚ), (70425/524288:ℚ), (-432205/524288:ℚ)]

private def mixed_00000010101100 : ℚ := (47/2048:ℚ)

private def form_00000010101100 : CornerBilinear := cornerBilinearOf 1 shift_00000010101100 mixed_00000010101100

private theorem check_00000010101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000010101100) (cross:=mixed_00000010101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000010101100) (ps:=profiles) box_00000010101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt13 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw19,pw19,pw90] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_00000010101101 : RayRectangle := box_0000001010110.half true true

private theorem check_00000010101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010101101 :=
  adaptiveCornerCheck_omitted (r:=box_00000010101101) (main:=1) ![⟨(9692210209335,9692210209340),
    (9908301040253,9908301040258),
    (9862225117251,9862225117256)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3499936163738,3499936163766),
    (6907329645557,6907329645606),
    (6666666666663,6666666666715)⟩,⟨(3712375823483,3712375823511),
    (7083989352498,7083989352546),
    (6787754984220,6787754984271)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0000001010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001010110 :=
  adaptiveCornerCheck_split box_0000001010110 true check_00000010101100 check_00000010101101

private def box_0000001010111 : RayRectangle := box_000000101011.half false true

private def pw91 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw92 := cornerPower qLo qHi (8319051/16777216:ℚ) (3289632176781,3289632176809) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (16707659/16777216:ℚ) (9934368445834,9934368445837) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (16453557/16777216:ℚ) (9695965584114,9695965584119) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (8712267/16777216:ℚ) (3539464425051,3539464425079) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw78,pw91,![pw92,pw93,pw94,pw95]⟩

private def pw96 := cornerPower qLo qHi (8255637/16777216:ℚ) (3249976321313,3249976321340) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (16644245/16777216:ℚ) (9874672317945,9874672317949) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (16385899/16777216:ℚ) (9632848565836,9632848565841) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (8779925/16777216:ℚ) (3583128954910,3583128954938) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw62,pw91,![pw96,pw97,pw98,pw99]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (-125/128:ℚ) (-31/32:ℚ) pw72.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-125/128:ℚ):ℝ) ((-31/32:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw72 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw100 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap10Cap : ℚ := cornerBlendUpper qHi (-9/16:ℚ) (-1/2:ℚ) pw100.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-9/16:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw100 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000001010111 : Fin 3 → ℚ := ![(1469/32768:ℚ), (1143785/8388608:ℚ), (-860705/1048576:ℚ)]

private def mixed_0000001010111 : ℚ := (51/2048:ℚ)

private def form_0000001010111 : CornerBilinear := cornerBilinearOf 1 shift_0000001010111 mixed_0000001010111

private theorem check_0000001010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000001010111) (cross:=mixed_0000001010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000001010111) (ps:=profiles) box_0000001010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt16 pt12 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw19,pw19,pw90] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_000000101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101011 :=
  adaptiveCornerCheck_split box_000000101011 false check_0000001010110 check_0000001010111

private theorem check_00000010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010101 :=
  adaptiveCornerCheck_split box_00000010101 true check_000000101010 check_000000101011

private theorem check_0000001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001010 :=
  adaptiveCornerCheck_split box_0000001010 false check_00000010100 check_00000010101

private def box_0000001011 : RayRectangle := box_000000101.half false true

private def pw101 := cornerPower qLo qHi (8002019/16777216:ℚ) (3093159771169,3093159771196) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (16390627/16777216:ℚ) (9637254292677,9637254292683) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (16115229/16777216:ℚ) (9381870703188,9381870703195) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (9050595/16777216:ℚ) (3759778581708,3759778581736) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw26,pw91,![pw101,pw102,pw103,pw104]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw36.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw36 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap12Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw100.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw100 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000001011 : Fin 3 → ℚ := ![(5737/131072:ℚ), (1122331/8388608:ℚ), (-866363/1048576:ℚ)]

private def mixed_0000001011 : ℚ := (737/32768:ℚ)

private def form_0000001011 : CornerBilinear := cornerBilinearOf 1 shift_0000001011 mixed_0000001011

private theorem check_0000001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000001011) (cross:=mixed_0000001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000001011) (ps:=profiles) box_0000001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt17 pt6 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw19,pw19,pw61] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_000000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101 :=
  adaptiveCornerCheck_split box_000000101 false check_0000001010 check_0000001011

private theorem check_00000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010 :=
  adaptiveCornerCheck_split box_00000010 true check_000000100 check_000000101

private def box_00000011 : RayRectangle := box_0000001.half false true

private def pw105 := cornerPower qLo qHi (1873745/4194304:ℚ) (2788324378889,2788324378916) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (3970897/4194304:ℚ) (9169030317576,9169030317584) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (3893423/4194304:ℚ) (8887115691324,8887115691334) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (2398033/4194304:ℚ) (4122527651061,4122527651088) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw7,pw91,![pw105,pw106,pw107,pw108]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw16.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap14Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw100.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw100 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw109 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def pw110 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_00000011 : Fin 3 → ℚ := ![(5541/131072:ℚ), (543635/4194304:ℚ), (-875867/1048576:ℚ)]

private def mixed_00000011 : ℚ := (4915/262144:ℚ)

private def form_00000011 : CornerBilinear := cornerBilinearOf 1 shift_00000011 mixed_00000011

private theorem check_00000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000011) (cross:=mixed_00000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000011) (ps:=profiles) box_00000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt18 pt3 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw19,pw19,pw110] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_0000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001 :=
  adaptiveCornerCheck_split box_0000001 false check_00000010 check_00000011

private theorem check_000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000 :=
  adaptiveCornerCheck_split box_000000 true check_0000000 check_0000001

private def box_000001 : RayRectangle := box_00000.half false true

private def pw111 := cornerPower qLo qHi (28104811/33554432:ℚ) (7551038222136,7551038222154) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (30615445/33554432:ℚ) (8647761990240,8647761990252) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (36493419/33554432:ℚ) (11423393094704,11423393094717) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw111,pw111,pw112,pw113]⟩

private def pw114 := cornerPower qLo qHi (12963669/33554432:ℚ) (2215009966911,2215009966936) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (29740885/33554432:ℚ) (8259510290702,8259510290715) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (28979371/33554432:ℚ) (7926834711235,7926834711250) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (21352277/33554432:ℚ) (4884980472475,4884980472502) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw3,pw91,![pw114,pw115,pw116,pw117]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw18.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw118 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def gap16Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw100.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw100 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw119 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_000001 : Fin 3 → ℚ := ![(541641/2097152:ℚ), (5266677/16777216:ℚ), (-1963927/4194304:ℚ)]

private def mixed_000001 : ℚ := (117695/262144:ℚ)

private def form_000001 : CornerBilinear := cornerBilinearOf 1 shift_000001 mixed_000001

private theorem check_000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000001) (cross:=mixed_000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000001) (ps:=profiles) box_000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt19 pt20 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw36,pw72,pw72,pw119] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_00000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000 :=
  adaptiveCornerCheck_split box_00000 false check_000000 check_000001

private def box_00001 : RayRectangle := box_0000.half false true

private def pw120 := cornerPower qLo qHi (5976593/8388608:ℚ) (5843003076901,5843003076926) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (6606319/8388608:ℚ) (6848433923515,6848433923535) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (10170897/8388608:ℚ) (13571029411313,13571029411344) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw91,pw0,![pw120,pw120,pw121,pw122]⟩

private def pw123 := cornerPower qLo qHi (16603/65536:ℚ) (1134742655915,1134742655934) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (49371/65536:ℚ) (6383177511196,6383177511219) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (48933/65536:ℚ) (6293655805843,6293655805866) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw91,pw91,![pw123,pw124,pw125,pw124]⟩

private def pw126 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw127 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw128 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.1)

private def shift_00001 : Fin 3 → ℚ := ![(-533123/4194304:ℚ), (208731/8388608:ℚ), (-235813/262144:ℚ)]

private def mixed_00001 : ℚ := (-132247/1048576:ℚ)

private def form_00001 : CornerBilinear := cornerBilinearOf 1 shift_00001 mixed_00001

private theorem check_00001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00001) (cross:=mixed_00001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00001) (ps:=profiles) box_00001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt21 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw126,pw127,pw36,pw128] (by decide +kernel) (gx:=gap14Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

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

private def box_000100000000 : RayRectangle := box_00010000000.half false false

private theorem check_000100000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000000 :=
  adaptiveCornerCheck_omitted (r:=box_000100000000) (main:=1) ![⟨(9876458053070,9876458053074),
    (10000000000000,10000000000000),
    (9908301040253,9908301040258)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3009222285514,3009222285541),
    (6666666666663,6666666666715),
    (6165745954114,6165745954171)⟩,⟨(3089100635975,3089100636003),
    (6787754984220,6787754984271),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000100000001 : RayRectangle := box_00010000000.half false true

private def box_0001000000010 : RayRectangle := box_000100000001.half false false

private def box_00010000000100 : RayRectangle := box_0001000000010.half true false

private theorem check_00010000000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000000100 :=
  adaptiveCornerCheck_omitted (r:=box_00010000000100) (main:=1) ![⟨(9692210209335,9692210209340),
    (9908301040253,9908301040258),
    (9862225117251,9862225117256)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3169748692871,3169748692899),
    (6666666666663,6666666666715),
    (6419674209098,6419674209153)⟩,⟨(3374702610724,3374702610752),
    (6847727501586,6847727501636),
    (6543997301413,6543997301466)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010000000101 : RayRectangle := box_0001000000010.half true true

private theorem check_00010000000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000000101 :=
  adaptiveCornerCheck_omitted (r:=box_00010000000101) (main:=1) ![⟨(9692210209335,9692210209340),
    (9908301040253,9908301040258),
    (9862225117251,9862225117256)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2851796025968,2851796025995),
    (6419674209098,6419674209153),
    (6165745954114,6165745954171)⟩,⟨(3049064919164,3049064919191),
    (6605534026833,6605534026886),
    (6293618815931,6293618815987)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001000000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000000010 :=
  adaptiveCornerCheck_split box_0001000000010 true check_00010000000100 check_00010000000101

private def box_0001000000011 : RayRectangle := box_000100000001.half false true

private def box_00010000000110 : RayRectangle := box_0001000000011.half true false

private def pw129 := cornerPower qLo qHi (15/32:ℚ) (3009222285514,3009222285541) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (1959175/4194304:ℚ) (2992488692618,2992488692645) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (4187399/4194304:ℚ) (9973919641532,9973919641535) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (4102905/4194304:ℚ) (9656825331552,9656825331557) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (2057479/4194304:ℚ) (3233942377817,3233942377844) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw78,pw129,![pw130,pw131,pw132,pw133]⟩

private def pw134 := cornerPower qLo qHi (7773349/16777216:ℚ) (2954237713819,2954237713846) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (16686245/16777216:ℚ) (9914195069660,9914195069664) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (16343899/16777216:ℚ) (9593744049309,9593744049315) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (8297637/16777216:ℚ) (3276221115856,3276221115884) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw62,pw129,![pw134,pw135,pw136,pw137]⟩

private def pw138 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def gap17Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-15/32:ℚ) pw138.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-15/32:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw138 (B:=(15/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010000000110 : Fin 3 → ℚ := ![(1565/32768:ℚ), (1189293/8388608:ℚ), (-53083/65536:ℚ)]

private def mixed_00010000000110 : ℚ := (63/2048:ℚ)

private def form_00010000000110 : CornerBilinear := cornerBilinearOf 1 shift_00010000000110 mixed_00010000000110

private theorem check_00010000000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010000000110) (cross:=mixed_00010000000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010000000110) (ps:=profiles) box_00010000000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt24 pt17 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw19,pw19,pw89] (by decide +kernel) (gx:=gap9Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_00010000000111 : RayRectangle := box_0001000000011.half true true

private theorem check_00010000000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000000111 :=
  adaptiveCornerCheck_omitted (r:=box_00010000000111) (main:=1) ![⟨(9570091093206,9570091093212),
    (9862225117251,9862225117256),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2851796025968,2851796025995),
    (6419674209098,6419674209153),
    (6165745954114,6165745954171)⟩,⟨(3129328777497,3129328777524),
    (6666666666663,6666666666715),
    (6356868209652,6356868209708)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001000000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000000011 :=
  adaptiveCornerCheck_split box_0001000000011 true check_00010000000110 check_00010000000111

private theorem check_000100000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000001 :=
  adaptiveCornerCheck_split box_000100000001 false check_0001000000010 check_0001000000011

private theorem check_00010000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000000 :=
  adaptiveCornerCheck_split box_00010000000 false check_000100000000 check_000100000001

private def box_00010000001 : RayRectangle := box_0001000000.half true true

private def box_000100000010 : RayRectangle := box_00010000001.half false false

private theorem check_000100000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000010 :=
  adaptiveCornerCheck_omitted (r:=box_000100000010) (main:=1) ![⟨(9876458053070,9876458053074),
    (10000000000000,10000000000000),
    (9908301040253,9908301040258)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2398568731244,2398568731270),
    (6165745954114,6165745954171),
    (5634096291049,5634096291111)⟩,⟨(2472087343773,2472087343799),
    (6293618815931,6293618815987),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000100000011 : RayRectangle := box_00010000001.half false true

private def box_0001000000110 : RayRectangle := box_000100000011.half true false

private theorem check_0001000000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000000110 :=
  adaptiveCornerCheck_omitted (r:=box_0001000000110) (main:=1) ![⟨(9631079216065,9631079216070),
    (9908301040253,9908301040258),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2546421912146,2546421912172),
    (6165745954114,6165745954171),
    (5904169184603,5904169184663)⟩,⟨(2774259099357,2774259099384),
    (6419674209098,6419674209153),
    (6035963051015,6035963051073)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001000000111 : RayRectangle := box_000100000011.half true true

private theorem check_0001000000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000000111 :=
  adaptiveCornerCheck_omitted (r:=box_0001000000111) (main:=1) ![⟨(9631079216065,9631079216070),
    (9908301040253,9908301040258),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2254005459782,2254005459808),
    (5904169184603,5904169184663),
    (5634096291049,5634096291111)⟩,⟨(2472087343773,2472087343799),
    (6165745954114,6165745954171),
    (5770253977045,5770253977105)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000100000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000011 :=
  adaptiveCornerCheck_split box_000100000011 true check_0001000000110 check_0001000000111

private theorem check_00010000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000001 :=
  adaptiveCornerCheck_split box_00010000001 false check_000100000010 check_000100000011

private theorem check_0001000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000000 :=
  adaptiveCornerCheck_split box_0001000000 true check_00010000000 check_00010000001

private def box_0001000001 : RayRectangle := box_000100000.half false true

private def box_00010000010 : RayRectangle := box_0001000001.half true false

private def pw139 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw140 := cornerPower qLo qHi (14584127/33554432:ℚ) (2669626379994,2669626380021) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (33458495/33554432:ℚ) (9954721528189,9954721528192) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (32601793/33554432:ℚ) (9553767003968,9553767003974) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (15632703/33554432:ℚ) (2980182587485,2980182587513) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw62,pw139,![pw140,pw141,pw142,pw143]⟩

private def pw144 := cornerPower qLo qHi (14078007/33554432:ℚ) (2524284683300,2524284683326) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (32952375/33554432:ℚ) (9717111137116,9717111137121) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (32059337/33554432:ℚ) (9303044638800,9303044638807) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (16175159/33554432:ℚ) (3145743229050,3145743229077) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw26,pw139,![pw144,pw145,pw146,pw147]⟩

private def pw148 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def gap18Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-7/16:ℚ) pw148.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-7/16:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw148 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010000010 : Fin 3 → ℚ := ![(6495/131072:ℚ), (1211883/8388608:ℚ), (-843975/1048576:ℚ)]

private def mixed_00010000010 : ℚ := (279/8192:ℚ)

private def form_00010000010 : CornerBilinear := cornerBilinearOf 1 shift_00010000010 mixed_00010000010

private theorem check_00010000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010000010) (cross:=mixed_00010000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010000010) (ps:=profiles) box_00010000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt26 pt18 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw19,pw19,pw60] (by decide +kernel) (gx:=gap11Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_00010000011 : RayRectangle := box_0001000001.half true true

private def box_000100000110 : RayRectangle := box_00010000011.half false false

private def box_0001000001100 : RayRectangle := box_000100000110.half false false

private def box_00010000011000 : RayRectangle := box_0001000001100.half true false

private def pw149 := cornerPower qLo qHi (13/32:ℚ) (2398568731244,2398568731270) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (6811869/16777216:ℚ) (2396407718305,2396407718331) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (16773341/16777216:ℚ) (9996339491139,9996339491142) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (16256803/16777216:ℚ) (9512839725959,9512839725965) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (7336157/16777216:ℚ) (2695257074219,2695257074245) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw62,pw149,![pw150,pw151,pw152,pw153]⟩

private def pw154 := cornerPower qLo qHi (123/128:ℚ) (9387986332496,9387986332503) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (3614395/8388608:ℚ) (2633004892674,2633004892701) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (8332987/8388608:ℚ) (9895112421460,9895112421464) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (8116549/8388608:ℚ) (9490863723686,9490863723692) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (3942075/8388608:ℚ) (3021257528399,3021257528426) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw154,pw139,![pw155,pw156,pw157,pw158]⟩

private def pw159 := cornerPower qLo qHi (13497359/33554432:ℚ) (2361269729815,2361269729841) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (33420303/33554432:ℚ) (9936717525619,9936717525623) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (32377841/33554432:ℚ) (9449958525623,9449958525630) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (14808079/33554432:ℚ) (2734892239707,2734892239734) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw154,pw149,![pw159,pw160,pw161,pw162]⟩

private def pw163 := cornerPower (2-qHi) (2-qLo) (128/123:ℚ) (10166750483946,10166750483953) (by decide +kernel)

private def gap19Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-123/128:ℚ) pw163.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-123/128:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw163 (B:=(123/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw164 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def gap20Cap : ℚ := cornerBlendUpper qHi (-7/16:ℚ) (-13/32:ℚ) pw164.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-7/16:ℚ):ℝ) ((-13/32:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw164 (B:=(13/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010000011000 : Fin 3 → ℚ := ![(6877/131072:ℚ), (2515717/16777216:ℚ), (-415269/524288:ℚ)]

private def mixed_00010000011000 : ℚ := (21/512:ℚ)

private def form_00010000011000 : CornerBilinear := cornerBilinearOf 1 shift_00010000011000 mixed_00010000011000

private theorem check_00010000011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010000011000) (cross:=mixed_00010000011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010000011000) (ps:=profiles) box_00010000011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt28 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw148,pw19,pw19,pw100] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_00010000011001 : RayRectangle := box_0001000001100.half true true

private theorem check_00010000011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000011001 :=
  adaptiveCornerCheck_omitted (r:=box_00010000011001) (main:=1) ![⟨(9448544411521,9448544411527),
    (9815995952123,9815995952130),
    (9769611793167,9769611793174)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2254005459782,2254005459808),
    (5904169184603,5904169184663),
    (5634096291049,5634096291111)⟩,⟨(2583893202641,2583893202668),
    (6229915170488,6229915170545),
    (5904169184603,5904169184663)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001000001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000001100 :=
  adaptiveCornerCheck_split box_0001000001100 true check_00010000011000 check_00010000011001

private def box_0001000001101 : RayRectangle := box_000100000110.half false true

private def pw165 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw166 := cornerPower qLo qHi (12539549/33554432:ℚ) (2101257563817,2101257563842) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (33511069/33554432:ℚ) (9979524986066,9979524986069) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (32287075/33554432:ℚ) (9408005060971,9408005060978) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (13850269/33554432:ℚ) (2459869641680,2459869641706) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw154,pw165,![pw166,pw167,pw168,pw169]⟩

private def pw170 := cornerPower qLo qHi (61/64:ℚ) (9267301907931,9267301907939) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (3582761/8388608:ℚ) (2596573594906,2596573594933) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (8301353/8388608:ℚ) (9835640715164,9835640715168) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (8082647/8388608:ℚ) (9428108852875,9428108852882) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (3975977/8388608:ℚ) (3062542967935,3062542967963) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw170,pw139,![pw171,pw172,pw173,pw174]⟩

private def pw175 := cornerPower qLo qHi (6206691/16777216:ℚ) (2067847260306,2067847260331) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (16692451/16777216:ℚ) (9920039966418,9920039966422) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (16075549/16777216:ℚ) (9345283380294,9345283380302) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (6993123/16777216:ℚ) (2498256443225,2498256443251) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw170,pw165,![pw175,pw176,pw177,pw178]⟩

private def pw179 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private def gap21Cap : ℚ := cornerBlendUpper qHi (-123/128:ℚ) (-61/64:ℚ) pw179.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((-123/128:ℚ):ℝ) ((-61/64:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw179 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw180 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap22Cap : ℚ := cornerBlendUpper qHi (-7/16:ℚ) (-3/8:ℚ) pw180.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((-7/16:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw180 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001000001101 : Fin 3 → ℚ := ![(7119/131072:ℚ), (320295/2097152:ℚ), (-206017/262144:ℚ)]

private def mixed_0001000001101 : ℚ := (369/8192:ℚ)

private def form_0001000001101 : CornerBilinear := cornerBilinearOf 1 shift_0001000001101 mixed_0001000001101

private theorem check_0001000001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000001101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001000001101) (cross:=mixed_0001000001101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001000001101) (ps:=profiles) box_0001000001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt31 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw148,pw19,pw72,pw100] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_000100000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000110 :=
  adaptiveCornerCheck_split box_000100000110 false check_0001000001100 check_0001000001101

private def box_000100000111 : RayRectangle := box_00010000011.half false true

private def pw181 := cornerPower qLo qHi (12161099/33554432:ℚ) (2001634955039,2001634955063) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (33132619/33554432:ℚ) (9801488116190,9801488116194) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (31879093/33554432:ℚ) (9220281856468,9220281856476) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (14258251/33554432:ℚ) (2575700575234,2575700575261) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw26,pw165,![pw181,pw182,pw183,pw184]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (-61/64:ℚ) (-15/16:ℚ) pw36.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((-61/64:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw36 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000100000111 : Fin 3 → ℚ := ![(14385/262144:ℚ), (2571327/16777216:ℚ), (-205773/262144:ℚ)]

private def mixed_000100000111 : ℚ := (377/8192:ℚ)

private def form_000100000111 : CornerBilinear := cornerBilinearOf 1 shift_000100000111 mixed_000100000111

private theorem check_000100000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100000111) (cross:=mixed_000100000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100000111) (ps:=profiles) box_000100000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt33 pt27 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw148,pw19,pw72,pw100] (by decide +kernel) (gx:=gap23Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_00010000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000011 :=
  adaptiveCornerCheck_split box_00010000011 false check_000100000110 check_000100000111

private theorem check_0001000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000001 :=
  adaptiveCornerCheck_split box_0001000001 true check_00010000010 check_00010000011

private theorem check_000100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000 :=
  adaptiveCornerCheck_split box_000100000 false check_0001000000 check_0001000001

private def box_000100001 : RayRectangle := box_00010000.half true true

private def box_0001000010 : RayRectangle := box_000100001.half false false

private def box_00010000100 : RayRectangle := box_0001000010.half true false

private theorem check_00010000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000100 :=
  adaptiveCornerCheck_omitted (r:=box_00010000100) (main:=1) ![⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1840611287094,1840611287117),
    (5634096291049,5634096291111),
    (5064145854069,5064145854135)⟩,⟨(1974967839573,1974967839597),
    (5904169184603,5904169184663),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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

private def box_00010000110 : RayRectangle := box_0001000011.half true false

private def box_000100001100 : RayRectangle := box_00010000110.half false false

private def box_0001000011000 : RayRectangle := box_000100001100.half true false

private theorem check_0001000011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000011000 :=
  adaptiveCornerCheck_omitted (r:=box_0001000011000) (main:=1) ![⟨(9387986332496,9387986332503),
    (9815995952123,9815995952130),
    (9723070854223,9723070854231)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1974967839573,1974967839597),
    (5634096291049,5634096291111),
    (5354505562457,5354505562521)⟩,⟨(2325872551396,2325872551422),
    (6035963051015,6035963051073),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001000011001 : RayRectangle := box_000100001100.half true true

private theorem check_0001000011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000011001 :=
  adaptiveCornerCheck_omitted (r:=box_0001000011001) (main:=1) ![⟨(9387986332496,9387986332503),
    (9815995952123,9815995952130),
    (9723070854223,9723070854231)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1709780940572,1709780940595),
    (5354505562457,5354505562521),
    (5064145854069,5064145854135)⟩,⟨(2043448135087,2043448135112),
    (5770253977045,5770253977105),
    (5354505562457,5354505562521)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000100001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100001100 :=
  adaptiveCornerCheck_split box_000100001100 true check_0001000011000 check_0001000011001

private def box_000100001101 : RayRectangle := box_00010000110.half false true

private def box_0001000011010 : RayRectangle := box_000100001101.half true false

private def pw185 := cornerPower qLo qHi (11/32:ℚ) (1840611287094,1840611287117) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (11458457/33554432:ℚ) (1821456696267,1821456696290) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (33478553/33554432:ℚ) (9964181840372,9964181840375) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (32057447/33554432:ℚ) (9302175390449,9302175390457) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (13031321/33554432:ℚ) (2233358835089,2233358835115) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw170,pw185,![pw186,pw187,pw188,pw189]⟩

private def pw190 := cornerPower qLo qHi (5603323/16777216:ℚ) (1758422339539,1758422339562) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (16613371/16777216:ℚ) (9845656505163,9845656505167) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (15892485/16777216:ℚ) (9177171894234,9177171894242) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (6651899/16777216:ℚ) (2307825037988,2307825038014) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw26,pw185,![pw190,pw191,pw192,pw193]⟩

private def pw194 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap24Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-11/32:ℚ) pw194.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-11/32:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw194 (B:=(11/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001000011010 : Fin 3 → ℚ := ![(15525/262144:ℚ), (2687739/16777216:ℚ), (-401845/524288:ℚ)]

private def mixed_0001000011010 : ℚ := (59/1024:ℚ)

private def form_0001000011010 : CornerBilinear := cornerBilinearOf 1 shift_0001000011010 mixed_0001000011010

private theorem check_0001000011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001000011010) (cross:=mixed_0001000011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001000011010) (ps:=profiles) box_0001000011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt35 pt34 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw180,pw19,pw72,pw148] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_0001000011011 : RayRectangle := box_000100001101.half true true

private def box_00010000110110 : RayRectangle := box_0001000011011.half false false

private theorem check_00010000110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000110110 :=
  adaptiveCornerCheck_omitted (r:=box_00010000110110) (main:=1) ![⟨(9207176050528,9207176050536),
    (9723070854223,9723070854231),
    (9676371313717,9676371313726)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1709780940572,1709780940595),
    (5354505562457,5354505562521),
    (5064145854069,5064145854135)⟩,⟨(2147774384999,2147774385024),
    (5837484050566,5837484050626),
    (5495562684031,5495562684094)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010000110111 : RayRectangle := box_0001000011011.half false true

private def pw195 := cornerPower qLo qHi (121/128:ℚ) (9147194757498,9147194757506) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (11332541/33554432:ℚ) (1789834473642,1789834473666) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (33352637/33554432:ℚ) (9904848797904,9904848797908) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (31921219/33554432:ℚ) (9239600438415,9239600438423) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (13167549/33554432:ℚ) (2270476392360,2270476392386) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw195,pw185,![pw196,pw197,pw198,pw199]⟩

private def pw200 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw201 := cornerPower qLo qHi (1297609/4194304:ℚ) (1557529060329,1557529060351) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (4181193/4194304:ℚ) (9950500878789,9950500878792) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (3978039/4194304:ℚ) (9195182140617,9195182140625) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (1526985/4194304:ℚ) (2015944718560,2015944718585) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw195,pw200,![pw201,pw202,pw203,pw204]⟩

private def pw205 := cornerPower qLo qHi (1281907/4194304:ℚ) (1527762826799,1527762826822) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (4165491/4194304:ℚ) (9891339108461,9891339108465) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (3960973/4194304:ℚ) (9132737318812,9132737318821) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (1544051/4194304:ℚ) (2051771659649,2051771659674) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw26,pw200,![pw205,pw206,pw207,pw208]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (-121/128:ℚ) (-15/16:ℚ) pw36.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((-121/128:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw36 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw209 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def gap26Cap : ℚ := cornerBlendUpper qHi (-11/32:ℚ) (-5/16:ℚ) pw209.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((-11/32:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw209 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010000110111 : Fin 3 → ℚ := ![(4123/65536:ℚ), (694863/4194304:ℚ), (-196811/262144:ℚ)]

private def mixed_00010000110111 : ℚ := (279/4096:ℚ)

private def form_00010000110111 : CornerBilinear := cornerBilinearOf 1 shift_00010000110111 mixed_00010000110111

private theorem check_00010000110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000110111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010000110111) (cross:=mixed_00010000110111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010000110111) (ps:=profiles) box_00010000110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt38 pt36 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw194,pw19,pw72,pw164] (by decide +kernel) (gx:=gap25Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_0001000011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000011011 :=
  adaptiveCornerCheck_split box_0001000011011 false check_00010000110110 check_00010000110111

private theorem check_000100001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100001101 :=
  adaptiveCornerCheck_split box_000100001101 true check_0001000011010 check_0001000011011

private theorem check_00010000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000110 :=
  adaptiveCornerCheck_split box_00010000110 false check_000100001100 check_000100001101

private def box_00010000111 : RayRectangle := box_0001000011.half true true

private def box_000100001110 : RayRectangle := box_00010000111.half false false

private theorem check_000100001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100001110 :=
  adaptiveCornerCheck_omitted (r:=box_000100001110) (main:=1) ![⟨(9387986332496,9387986332503),
    (9815995952123,9815995952130),
    (9723070854223,9723070854231)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1339159542896,1339159542917),
    (5064145854069,5064145854135),
    (4444444444440,4444444444509)⟩,⟨(1645709407092,1645709407115),
    (5495562684031,5495562684094),
    (4761456152524,4761456152591)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000100001111 : RayRectangle := box_00010000111.half false true

private def box_0001000011110 : RayRectangle := box_000100001111.half true false

private theorem check_0001000011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000011110 :=
  adaptiveCornerCheck_omitted (r:=box_0001000011110) (main:=1) ![⟨(9147194757498,9147194757506),
    (9723070854223,9723070854231),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1458978784957,1458978784979),
    (5064145854069,5064145854135),
    (4761456152524,4761456152591)⟩,⟨(1907352913248,1907352913272),
    (5634096291049,5634096291111),
    (5210760961746,5210760961811)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001000011111 : RayRectangle := box_000100001111.half true true

private theorem check_0001000011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000011111 :=
  adaptiveCornerCheck_omitted (r:=box_0001000011111) (main:=1) ![⟨(9147194757498,9147194757506),
    (9723070854223,9723070854231),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1223172958066,1223172958086),
    (4761456152524,4761456152591),
    (4444444444440,4444444444509)⟩,⟨(1645709407092,1645709407115),
    (5354505562457,5354505562521),
    (4914454854596,4914454854663)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000100001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100001111 :=
  adaptiveCornerCheck_split box_000100001111 true check_0001000011110 check_0001000011111

private theorem check_00010000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000111 :=
  adaptiveCornerCheck_split box_00010000111 false check_000100001110 check_000100001111

private theorem check_0001000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000011 :=
  adaptiveCornerCheck_split box_0001000011 true check_00010000110 check_00010000111

private theorem check_000100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100001 :=
  adaptiveCornerCheck_split box_000100001 false check_0001000010 check_0001000011

private theorem check_00010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000 :=
  adaptiveCornerCheck_split box_00010000 true check_000100000 check_000100001

private def box_00010001 : RayRectangle := box_0001000.half false true

private def box_000100010 : RayRectangle := box_00010001.half true false

private def pw210 := cornerPower qLo qHi (2788179/8388608:ℚ) (1745029124669,1745029124692) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (8031059/8388608:ℚ) (9332911154131,9332911154139) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (7697581/8388608:ℚ) (8726185124987,8726185124998) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (3836755/8388608:ℚ) (2894324993672,2894324993699) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw7,pw165,![pw210,pw211,pw212,pw213]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw180.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw180 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000100010 : Fin 3 → ℚ := ![(28639/524288:ℚ), (635007/4194304:ℚ), (-830181/1048576:ℚ)]

private def mixed_000100010 : ℚ := (5695/131072:ℚ)

private def form_000100010 : CornerBilinear := cornerBilinearOf 1 shift_000100010 mixed_000100010

private theorem check_000100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100010) (cross:=mixed_000100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100010) (ps:=profiles) box_000100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt34 pt19 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw19,pw72,pw90] (by decide +kernel) (gx:=gap13Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_000100011 : RayRectangle := box_00010001.half true true

private def box_0001000110 : RayRectangle := box_000100011.half false false

private def box_00010001100 : RayRectangle := box_0001000110.half true false

private def pw214 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (728547/2097152:ℚ) (1871669089506,1871669089530) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (2039267/2097152:ℚ) (9566068470082,9566068470088) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (1958429/2097152:ℚ) (8972048689261,8972048689270) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (925155/2097152:ℚ) (2733253451152,2733253451179) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw214,pw165,![pw215,pw216,pw217,pw218]⟩

private def pw219 := cornerPower qLo qHi (9753067/33554432:ℚ) (1410897157194,1410897157215) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (32821739/33554432:ℚ) (9656125414132,9656125414137) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (31141397/33554432:ℚ) (8884408349520,8884408349530) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (12898795/33554432:ℚ) (2197467088569,2197467088594) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw214,pw200,![pw219,pw220,pw221,pw222]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-29/32:ℚ) pw127.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-29/32:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw127 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap29Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-5/16:ℚ) pw209.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw209 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010001100 : Fin 3 → ℚ := ![(32889/524288:ℚ), (2761287/16777216:ℚ), (-792527/1048576:ℚ)]

private def mixed_00010001100 : ℚ := (1079/16384:ℚ)

private def form_00010001100 : CornerBilinear := cornerBilinearOf 1 shift_00010001100 mixed_00010001100

private theorem check_00010001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010001100) (cross:=mixed_00010001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010001100) (ps:=profiles) box_00010001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt39 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw180,pw19,pw72,pw138] (by decide +kernel) (gx:=gap28Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_00010001101 : RayRectangle := box_0001000110.half true true

private def box_000100011010 : RayRectangle := box_00010001101.half false false

private def box_0001000110100 : RayRectangle := box_000100011010.half true false

private def pw223 := cornerPower qLo qHi (9/32:ℚ) (1339159542896,1339159542917) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (1163413/4194304:ℚ) (1310066032977,1310066032998) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (4178069/4194304:ℚ) (9938719942199,9938719942203) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (3948395/4194304:ℚ) (9086814774489,9086814774498) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (1425557/4194304:ℚ) (1807869993600,1807869993624) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw26,pw223,![pw224,pw225,pw226,pw227]⟩

private def pw228 := cornerPower qLo qHi (59/64:ℚ) (8790356821163,8790356821174) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (10004105/33554432:ℚ) (1468887864501,1468887864523) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (33072777/33554432:ℚ) (9773444642760,9773444642765) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (31414647/33554432:ℚ) (9008282694784,9008282694793) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (12625545/33554432:ℚ) (2124143255431,2124143255456) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw228,pw200,![pw229,pw230,pw231,pw232]⟩

private def pw233 := cornerPower qLo qHi (9056829/33554432:ℚ) (1254628003119,1254628003139) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (33174077/33554432:ℚ) (9820933766608,9820933766612) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (31313347/33554432:ℚ) (8962285824397,8962285824407) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (11678269/33554432:ℚ) (1877147903660,1877147903684) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw228,pw223,![pw233,pw234,pw235,pw236]⟩

private def pw237 := cornerPower (2-qHi) (2-qLo) (64/59:ℚ) (10343378781811,10343378781823) (by decide +kernel)

private def gap30Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-59/64:ℚ) pw237.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-59/64:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw237 (B:=(59/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw238 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def gap31Cap : ℚ := cornerBlendUpper qHi (-5/16:ℚ) (-9/32:ℚ) pw238.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((-5/16:ℚ):ℝ) ((-9/32:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw238 (B:=(9/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001000110100 : Fin 3 → ℚ := ![(17753/262144:ℚ), (722373/4194304:ℚ), (-2993/4096:ℚ)]

private def mixed_0001000110100 : ℚ := (169/2048:ℚ)

private def form_0001000110100 : CornerBilinear := cornerBilinearOf 1 shift_0001000110100 mixed_0001000110100

private theorem check_0001000110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001000110100) (cross:=mixed_0001000110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001000110100) (ps:=profiles) box_0001000110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt43 pt44 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw209,pw19,pw72,pw164] (by decide +kernel) (gx:=gap30Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_0001000110101 : RayRectangle := box_000100011010.half true true

private theorem check_0001000110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000110101 :=
  adaptiveCornerCheck_omitted (r:=box_0001000110101) (main:=1) ![⟨(8908720203670,8908720203680),
    (9629511313651,9629511313660),
    (9535302314482,9535302314493)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1223172958066,1223172958086),
    (4761456152524,4761456152591),
    (4444444444440,4444444444509)⟩,⟨(1774751145532,1774751145556),
    (5495562684031,5495562684094),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000100011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100011010 :=
  adaptiveCornerCheck_split box_000100011010 true check_0001000110100 check_0001000110101

private def box_000100011011 : RayRectangle := box_00010001101.half false true

private def pw239 := cornerPower qLo qHi (8113585/33554432:ℚ) (1053930114805,1053930114823) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (33279409/33554432:ℚ) (9870403116868,9870403116871) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (31208015/33554432:ℚ) (8914550384247,8914550384257) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (10735025/33554432:ℚ) (1642584923513,1642584923536) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw228,pw118,![pw239,pw240,pw241,pw242]⟩

private def pw243 := cornerPower qLo qHi (3932047/16777216:ℚ) (1003028407857,1003028407875) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (16514959/16777216:ℚ) (9753378063246,9753378063250) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (15466609/16777216:ℚ) (8790458612996,8790458613006) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (5504911/16777216:ℚ) (1709725314796,1709725314819) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw214,pw118,![pw243,pw244,pw245,pw246]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (-59/64:ℚ) (-29/32:ℚ) pw127.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((-59/64:ℚ):ℝ) ((-29/32:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw127 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw247 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap33Cap : ℚ := cornerBlendUpper qHi (-5/16:ℚ) (-1/4:ℚ) pw247.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((-5/16:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw247 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000100011011 : Fin 3 → ℚ := ![(18841/262144:ℚ), (743461/4194304:ℚ), (-750671/1048576:ℚ)]

private def mixed_000100011011 : ℚ := (1547/16384:ℚ)

private def form_000100011011 : CornerBilinear := cornerBilinearOf 1 shift_000100011011 mixed_000100011011

private theorem check_000100011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100011011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100011011) (cross:=mixed_000100011011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100011011) (ps:=profiles) box_000100011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt46 pt42 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw209,pw19,pw36,pw164] (by decide +kernel) (gx:=gap32Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private theorem check_00010001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001101 :=
  adaptiveCornerCheck_split box_00010001101 false check_000100011010 check_000100011011

private theorem check_0001000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000110 :=
  adaptiveCornerCheck_split box_0001000110 true check_00010001100 check_00010001101

private def box_0001000111 : RayRectangle := box_000100011.half false true

private def pw248 := cornerPower qLo qHi (3682841/16777216:ℚ) (904156619233,904156619250) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (16265753/16777216:ℚ) (9521141807292,9521141807298) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (15191527/16777216:ℚ) (8543952950883,8543952950895) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (5779993/16777216:ℚ) (1847102982554,1847102982578) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw7,pw118,![pw248,pw249,pw250,pw251]⟩

private def gap34Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw16.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap35Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw247.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw247 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001000111 : Fin 3 → ℚ := ![(9281/131072:ℚ), (1464119/8388608:ℚ), (-766205/1048576:ℚ)]

private def mixed_0001000111 : ℚ := (703/8192:ℚ)

private def form_0001000111 : CornerBilinear := cornerBilinearOf 1 shift_0001000111 mixed_0001000111

private theorem check_0001000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001000111) (cross:=mixed_0001000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001000111) (ps:=profiles) box_0001000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt47 pt40 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw180,pw19,pw36,pw138] (by decide +kernel) (gx:=gap34Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private theorem check_000100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100011 :=
  adaptiveCornerCheck_split box_000100011 false check_0001000110 check_0001000111

private theorem check_00010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001 :=
  adaptiveCornerCheck_split box_00010001 true check_000100010 check_000100011

private theorem check_0001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000 :=
  adaptiveCornerCheck_split box_0001000 false check_00010000 check_00010001

private def box_0001001 : RayRectangle := box_000100.half false true

private def pw252 := cornerPower qLo qHi (5381543/33554432:ℚ) (549798472921,549798472935) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (30547367/33554432:ℚ) (8617303645463,8617303645475) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (28172889/33554432:ℚ) (7580048992020,7580048992037) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (13770151/33554432:ℚ) (2437354898989,2437354899015) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw3,pw118,![pw252,pw253,pw254,pw255]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw247.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw247 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001001 : Fin 3 → ℚ := ![(155165/2097152:ℚ), (2924711/16777216:ℚ), (-1567455/2097152:ℚ)]

private def mixed_0001001 : ℚ := (5269/65536:ℚ)

private def form_0001001 : CornerBilinear := cornerBilinearOf 1 shift_0001001 mixed_0001001

private theorem check_0001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001001) (cross:=mixed_0001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001001) (ps:=profiles) box_0001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt48 pt21 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw138,pw19,pw36,pw61] (by decide +kernel) (gx:=gap15Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private theorem check_000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100 :=
  adaptiveCornerCheck_split box_000100 false check_0001000 check_0001001

private def box_000101 : RayRectangle := box_00010.half true true

private def box_0001010 : RayRectangle := box_000101.half false false

private def box_00010100 : RayRectangle := box_0001010.half true false

private def box_000101000 : RayRectangle := box_00010100.half false false

private def box_0001010000 : RayRectangle := box_000101000.half false false

private def box_00010100000 : RayRectangle := box_0001010000.half true false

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

private def box_00010100001 : RayRectangle := box_0001010000.half true true

private theorem check_00010100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100001 :=
  adaptiveCornerCheck_omitted (r:=box_00010100001) (main:=1) ![⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩,⟨(613537095697,613537095711),
    (4110497302741,4110497302810),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010000 :=
  adaptiveCornerCheck_split box_0001010000 true check_00010100000 check_00010100001

private def box_0001010001 : RayRectangle := box_000101000.half false true

private def box_00010100010 : RayRectangle := box_0001010001.half true false

private theorem check_00010100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100010 :=
  adaptiveCornerCheck_omitted (r:=box_00010100010) (main:=1) ![⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(899171284973,899171284991),
    (4444444444440,4444444444509),
    (3756064194031,3756064194101)⟩,⟨(1223172958066,1223172958086),
    (5064145854069,5064145854135),
    (4110497302741,4110497302810)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010100011 : RayRectangle := box_0001010001.half true true

private theorem check_00010100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100011 :=
  adaptiveCornerCheck_omitted (r:=box_00010100011) (main:=1) ![⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩,⟨(799522910413,799522910430),
    (4444444444440,4444444444509),
    (3376097236044,3376097236114)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010001 :=
  adaptiveCornerCheck_split box_0001010001 true check_00010100010 check_00010100011

private theorem check_000101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101000 :=
  adaptiveCornerCheck_split box_000101000 false check_0001010000 check_0001010001

private def box_000101001 : RayRectangle := box_00010100.half false true

private def box_0001010010 : RayRectangle := box_000101001.half false false

private def box_00010100100 : RayRectangle := box_0001010010.half true false

private def box_000101001000 : RayRectangle := box_00010100100.half false false

private theorem check_000101001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101001000 :=
  adaptiveCornerCheck_omitted (r:=box_000101001000) (main:=1) ![⟨(8908720203670,8908720203680),
    (9629511313651,9629511313660),
    (9535302314482,9535302314493)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(899171284973,899171284991),
    (4444444444440,4444444444509),
    (3756064194031,3756064194101)⟩,⟨(1398595553510,1398595553531),
    (5210760961746,5210760961811),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000101001001 : RayRectangle := box_00010100100.half false true

private def pw256 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw257 := cornerPower qLo qHi (6241841/33554432:ℚ) (695479678487,695479678502) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (33504817/33554432:ℚ) (9976574212737,9976574212740) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (30982607/33554432:ℚ) (8812714165112,8812714165123) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (8863281/33554432:ℚ) (1212398565287,1212398565307) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw228,pw256,![pw257,pw258,pw259,pw260]⟩

private def pw261 := cornerPower qLo qHi (5994637/33554432:ℚ) (652331951977,652331951992) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (33257613/33554432:ℚ) (9860159062664,9860159062668) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (30705523/33554432:ℚ) (8688124140787,8688124140798) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (9140365/33554432:ℚ) (1273018777385,1273018777406) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw214,pw256,![pw261,pw262,pw263,pw264]⟩

private def pw265 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def gap37Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-3/16:ℚ) pw265.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw265 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000101001001 : Fin 3 → ℚ := ![(21801/262144:ℚ), (805897/4194304:ℚ), (-688235/1048576:ℚ)]

private def mixed_000101001001 : ℚ := (2287/16384:ℚ)

private def form_000101001001 : CornerBilinear := cornerBilinearOf 1 shift_000101001001 mixed_000101001001

private theorem check_000101001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101001001) (cross:=mixed_000101001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101001001) (ps:=profiles) box_000101001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt50 pt47 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw247,pw19,pw36,pw194] (by decide +kernel) (gx:=gap32Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private theorem check_00010100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100100 :=
  adaptiveCornerCheck_split box_00010100100 false check_000101001000 check_000101001001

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

private def pw266 := cornerPower qLo qHi (2750589/16777216:ℚ) (569296023555,569296023569) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (16382077/16777216:ℚ) (9629287627086,9629287627092) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (15075203/16777216:ℚ) (8440493307870,8440493307882) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (4847741/16777216:ℚ) (1397716675911,1397716675932) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw7,pw256,![pw266,pw267,pw268,pw269]⟩

private def shift_00010100110 : Fin 3 → ℚ := ![(5711/65536:ℚ), (1642041/8388608:ℚ), (-169311/262144:ℚ)]

private def mixed_00010100110 : ℚ := (4953/32768:ℚ)

private def form_00010100110 : CornerBilinear := cornerBilinearOf 1 shift_00010100110 mixed_00010100110

private theorem check_00010100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010100110) (cross:=mixed_00010100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010100110) (ps:=profiles) box_00010100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt51 pt48 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw247,pw19,pw36,pw180] (by decide +kernel) (gx:=gap34Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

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

private def box_00010101 : RayRectangle := box_0001010.half true true

private def box_000101010 : RayRectangle := box_00010101.half true false

private def box_0001010100 : RayRectangle := box_000101010.half false false

private theorem check_0001010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010100 :=
  adaptiveCornerCheck_omitted (r:=box_0001010100) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩,⟨(370370370368,370370370380),
    (3756064194031,3756064194101),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001010101 : RayRectangle := box_000101010.half false true

private theorem check_0001010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010101 :=
  adaptiveCornerCheck_omitted (r:=box_0001010101) (main:=1) ![⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101010 :=
  adaptiveCornerCheck_split box_000101010 false check_0001010100 check_0001010101

private def box_000101011 : RayRectangle := box_00010101.half true true

private def box_0001010110 : RayRectangle := box_000101011.half false false

private def box_00010101100 : RayRectangle := box_0001010110.half true false

private theorem check_00010101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010101100 :=
  adaptiveCornerCheck_omitted (r:=box_00010101100) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1975308641971,1975308642033),
    (1316872427980,1316872428031)⟩,⟨(175838397709,175838397717),
    (2962962962958,2962962963027),
    (1316872427980,1316872428031)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010101101 : RayRectangle := box_0001010110.half true true

private theorem check_00010101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010101101 :=
  adaptiveCornerCheck_omitted (r:=box_00010101101) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (0,0)⟩,⟨(78251337374,78251337380),
    (2504042796019,2504042796085),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010110 :=
  adaptiveCornerCheck_split box_0001010110 true check_00010101100 check_00010101101

private def box_0001010111 : RayRectangle := box_000101011.half false true

private theorem check_0001010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010111 :=
  adaptiveCornerCheck_omitted (r:=box_0001010111) (main:=1) ![⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(370370370368,370370370380),
    (3756064194031,3756064194101),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101011 :=
  adaptiveCornerCheck_split box_000101011 false check_0001010110 check_0001010111

private theorem check_00010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010101 :=
  adaptiveCornerCheck_split box_00010101 true check_000101010 check_000101011

private theorem check_0001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010 :=
  adaptiveCornerCheck_split box_0001010 true check_00010100 check_00010101

private def box_0001011 : RayRectangle := box_000101.half false true

private def box_00010110 : RayRectangle := box_0001011.half true false

private def pw270 := cornerPower qLo qHi (3667749/33554432:ℚ) (299430371694,299430371704) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (33027877/33554432:ℚ) (9752422846977,9752422846982) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (29886683/33554432:ℚ) (8323777997497,8323777997510) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (7862053/33554432:ℚ) (1002615841733,1002615841752) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw7,pw17,![pw270,pw271,pw272,pw273]⟩

private def pw274 := cornerPower qLo qHi (1761877/33554432:ℚ) (93671120767,93671120773) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (31122005/33554432:ℚ) (8875641311251,8875641311262) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (27598251/33554432:ℚ) (7336465458493,7336465458511) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (10150485/33554432:ℚ) (1503098570975,1503098570997) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw274,pw275,pw276,pw277]⟩

private def pw278 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap38Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw278.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw278 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010110 : Fin 3 → ℚ := ![(269547/2097152:ℚ), (3953797/16777216:ℚ), (-65807/131072:ℚ)]

private def mixed_00010110 : ℚ := (78267/262144:ℚ)

private def form_00010110 : CornerBilinear := cornerBilinearOf 1 shift_00010110 mixed_00010110

private theorem check_00010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010110) (cross:=mixed_00010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010110) (ps:=profiles) box_00010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt53 pt49 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw247,pw19,pw127,pw148] (by decide +kernel) (gx:=gap15Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private def box_00010111 : RayRectangle := box_0001011.half true true

private def box_000101110 : RayRectangle := box_00010111.half false false

private def box_0001011100 : RayRectangle := box_000101110.half true false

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

private def box_0001011101 : RayRectangle := box_000101110.half true true

private theorem check_0001011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011101 :=
  adaptiveCornerCheck_omitted (r:=box_0001011101) (main:=1) ![⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101110 :=
  adaptiveCornerCheck_split box_000101110 true check_0001011100 check_0001011101

private def box_000101111 : RayRectangle := box_00010111.half false true

private def box_0001011110 : RayRectangle := box_000101111.half true false

private def pw279 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw280 := cornerPower qLo qHi (2706043/33554432:ℚ) (184917457339,184917457347) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (32066171/33554432:ℚ) (9306187980613,9306187980620) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (28751237/33554432:ℚ) (7828157323259,7828157323274) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (8997499/33554432:ℚ) (1241626352740,1241626352760) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw279,pw17,![pw280,pw281,pw282,pw283]⟩

private def pw284 := cornerPower qLo qHi (974455/33554432:ℚ) (36637977556,36637977560) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (32431735/33554432:ℚ) (9474901759563,9474901759569) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (28385673/33554432:ℚ) (7670989193349,7670989193366) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (7265911/33554432:ℚ) (884822394056,884822394073) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw279,pw15,![pw284,pw285,pw286,pw287]⟩

private def pw288 := cornerPower qLo qHi (143797/33554432:ℚ) (1765260052,1765260055) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (31601077/33554432:ℚ) (9093161090184,9093161090193) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (27119179/33554432:ℚ) (7135644441939,7135644441958) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (8532405/33554432:ℚ) (1141450252102,1141450252122) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw288,pw289,pw290,pw291]⟩

private def gap39Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw18.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw292 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.1)

private def gap40Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw292.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw292 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw293 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (HlawkaLower.criticalCornerPowers.2.1.2.1)

private def shift_0001011110 : Fin 3 → ℚ := ![(165713/524288:ℚ), (6697133/16777216:ℚ), (49537/65536:ℚ)]

private def mixed_0001011110 : ℚ := (28377/16384:ℚ)

private def form_0001011110 : CornerBilinear := cornerBilinearOf 1 shift_0001011110 mixed_0001011110

private theorem check_0001011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001011110) (cross:=mixed_0001011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001011110) (ps:=profiles) box_0001011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt56 pt54 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw293,pw72,pw16,pw209] (by decide +kernel) (gx:=gap39Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private def box_0001011111 : RayRectangle := box_000101111.half true true

private theorem check_0001011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011111 :=
  adaptiveCornerCheck_omitted (r:=box_0001011111) (main:=1) ![⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(1111111111109,1111111111128),
    (5064145854069,5064145854135),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101111 :=
  adaptiveCornerCheck_split box_000101111 true check_0001011110 check_0001011111

private theorem check_00010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111 :=
  adaptiveCornerCheck_split box_00010111 false check_000101110 check_000101111

private theorem check_0001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011 :=
  adaptiveCornerCheck_split box_0001011 true check_00010110 check_00010111

private theorem check_000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101 :=
  adaptiveCornerCheck_split box_000101 false check_0001010 check_0001011

private theorem check_00010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_split box_00010 true check_000100 check_000101

private def box_00011 : RayRectangle := box_0001.half false true

private def box_000110 : RayRectangle := box_00011.half true false

private def pw294 := cornerPower qLo qHi (1508393/33554432:ℚ) (73228887750,73228887755) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (26674217/33554432:ℚ) (6950970919952,6950970919972) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (23657431/33554432:ℚ) (5746861505781,5746861505806) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (18285609/33554432:ℚ) (3820671978268,3820671978296) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw91,pw118,![pw294,pw295,pw296,pw297]⟩

private def shift_000110 : Fin 3 → ℚ := ![(910937/4194304:ℚ), (1181633/4194304:ℚ), (-1618473/4194304:ℚ)]

private def mixed_000110 : ℚ := (589783/1048576:ℚ)

private def form_000110 : CornerBilinear := cornerBilinearOf 1 shift_000110 mixed_000110

private theorem check_000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000110) (cross:=mixed_000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000110) (ps:=profiles) box_000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt49 pt23 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw164,pw36,pw16,pw38] (by decide +kernel) (gx:=gap14Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private def box_000111 : RayRectangle := box_00011.half true true

private def pw298 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw299 := cornerPower qLo qHi (645531/16777216:ℚ) (57225635894,57225635899) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (16131685/16777216:ℚ) (9397059588528,9397059588535) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (13228443/16777216:ℚ) (6861422666367,6861422666387) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (3548773/16777216:ℚ) (852546827464,852546827481) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw3,pw298,![pw299,pw300,pw301,pw302]⟩

private def pw303 := cornerPower qLo qHi (40951/262144:ℚ) (527331493360,527331493374) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (221193/262144:ℚ) (7639758416042,7639758416059) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (172023/262144:ℚ) (5128917510007,5128917510033) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (90121/262144:ℚ) (1840902663001,1840902663025) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw91,pw298,![pw303,pw304,pw305,pw306]⟩

private def gap41Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap41 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_000111 : Fin 3 → ℚ := ![(121819/2097152:ℚ), (908539/4194304:ℚ), (-2710849/4194304:ℚ)]

private def mixed_000111 : ℚ := (-19379/262144:ℚ)

private def form_000111 : CornerBilinear := cornerBilinearOf 1 shift_000111 mixed_000111

private theorem check_000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000111) (cross:=mixed_000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000111) (ps:=profiles) box_000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt59 pt58 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw265,pw72,pw126,pw60] (by decide +kernel) (gx:=gap14Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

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

private def box_0010000 : RayRectangle := box_001000.half false false

private def box_00100000 : RayRectangle := box_0010000.half true false

private def box_001000000 : RayRectangle := box_00100000.half true false

private def box_0010000000 : RayRectangle := box_001000000.half false false

private def pw307 := cornerPower qLo qHi (1533741/33554432:ℚ) (75188883173,75188883179) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (35088173/33554432:ℚ) (10734096407363,10734096407371) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (32020691/33554432:ℚ) (9285276540981,9285276540989) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw0,pw298,![pw307,pw308,pw309,pw307]⟩

private def pw310 := cornerPower qLo qHi (5405/16777216:ℚ) (29203242,29203245) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (17831197/16777216:ℚ) (11013847585882,11013847585892) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (15723235/16777216:ℚ) (9022750363978,9022750363988) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw310,pw311,pw312,pw310]⟩

private def pw313 := cornerPower qLo qHi (82479/4194304:ℚ) (19749327189,19749327193) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (4276783/4194304:ℚ) (10313463122091,10313463122096) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (3849681/4194304:ℚ) (8729385364279,8729385364290) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (344623/4194304:ℚ) (190465095945,190465095953) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw26,pw298,![pw313,pw314,pw315,pw316]⟩

private def pw317 := cornerPower qLo qHi (339/16384:ℚ) (21407900367,21407900371) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (17069/16384:ℚ) (10670715313880,10670715313887) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (14675/16384:ℚ) (8397934721478,8397934721491) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (685/16384:ℚ) (65277821649,65277821654) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw26,pw15,![pw317,pw318,pw319,pw320]⟩

private def gap42Cap : ℚ := 4*(pw35.cert.values.hi)

private theorem gap42 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_uniform pw35 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000000 : Fin 3 → ℚ := ![(174667/1048576:ℚ), (4328413/16777216:ℚ), (2226877/1048576:ℚ)]

private def mixed_0010000000 : ℚ := (168827/65536:ℚ)

private def form_0010000000 : CornerBilinear := cornerBilinearOf 1 shift_0010000000 mixed_0010000000

private theorem check_0010000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000000) (cross:=mixed_0010000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000000) (ps:=profiles) box_0010000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt62 pt63 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw292,pw119,pw72,pw293] (by decide +kernel) (gx:=gap2Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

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

private def pw321 := cornerPower qLo qHi (182803/4194304:ℚ) (69723412650,69723412655) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (4535789/4194304:ℚ) (11320810827992,11320810828005) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (3852819/4194304:ℚ) (8740666020645,8740666020656) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw321,pw322,pw323,pw321]⟩

private def pw324 := cornerPower qLo qHi (1584333/33554432:ℚ) (79157632094,79157632100) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (34067251/33554432:ℚ) (10243313459868,10243313459873) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (28847309/33554432:ℚ) (7869656824478,7869656824494) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (2609971/33554432:ℚ) (174620637129,174620637137) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw324,pw325,pw326,pw327]⟩

private def pw328 := cornerPower qLo qHi (3350611/33554432:ℚ) (259445116426,259445116436) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (34398125/33554432:ℚ) (10401443836328,10401443836334) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (28516435/33554432:ℚ) (7727072950805,7727072950821) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (843693/33554432:ℚ) (29157397058,29157397063) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw7,pw17,![pw328,pw329,pw330,pw331]⟩

private def gap43Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw292.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw292 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001000001 : Fin 3 → ℚ := ![(795053/2097152:ℚ), (1961117/4194304:ℚ), (-1384505/524288:ℚ)]

private def mixed_001000001 : ℚ := (-73261/32768:ℚ)

private def form_001000001 : CornerBilinear := cornerBilinearOf 1 shift_001000001 mixed_001000001

private theorem check_001000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000001) (cross:=mixed_001000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000001) (ps:=profiles) box_001000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt65 pt66 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw278,pw119,pw36,pw293] (by decide +kernel) (gx:=gap0Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private theorem check_00100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000 :=
  adaptiveCornerCheck_split box_00100000 true check_001000000 check_001000001

private def box_00100001 : RayRectangle := box_0010000.half true true

private def pw332 := cornerPower qLo qHi (628935/4194304:ℚ) (494202670831,494202670844) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (4613945/4194304:ℚ) (11631541466107,11631541466122) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (3774663/4194304:ℚ) (8461311617902,8461311617914) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw0,pw118,![pw332,pw333,pw334,pw332]⟩

private def pw335 := cornerPower qLo qHi (879789/4194304:ℚ) (841297217721,841297217738) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (4363091/4194304:ℚ) (10645285864340,10645285864348) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (3501229/4194304:ℚ) (7510632497332,7510632497350) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (355501/4194304:ℚ) (200081508915,200081508924) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw7,pw118,![pw335,pw336,pw337,pw338]⟩

private def gap44Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw278.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw278 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw339 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw340 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.1)

private def pw341 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def shift_00100001 : Fin 3 → ℚ := ![(163805/1048576:ℚ), (590939/2097152:ℚ), (-302633/262144:ℚ)]

private def mixed_00100001 : ℚ := (-118645/262144:ℚ)

private def form_00100001 : CornerBilinear := cornerBilinearOf 1 shift_00100001 mixed_00100001

private theorem check_00100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100001) (cross:=mixed_00100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100001) (ps:=profiles) box_00100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt68 pt67 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw339,pw340,pw36,pw341] (by decide +kernel) (gx:=gap0Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private theorem check_0010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000 :=
  adaptiveCornerCheck_split box_0010000 true check_00100000 check_00100001

private def box_0010001 : RayRectangle := box_001000.half false true

private def box_00100010 : RayRectangle := box_0010001.half true false

private def box_001000100 : RayRectangle := box_00100010.half true false

private theorem check_001000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000100 :=
  adaptiveCornerCheck_omitted (r:=box_001000100) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩,⟨(527515193131,527515193144),
    (4444444444440,4444444444509),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001000101 : RayRectangle := box_00100010.half true true

private theorem check_001000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000101 :=
  adaptiveCornerCheck_omitted (r:=box_001000101) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(234754012125,234754012134),
    (3756064194031,3756064194101),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100010 :=
  adaptiveCornerCheck_split box_00100010 true check_001000100 check_001000101

private def box_00100011 : RayRectangle := box_0010001.half true true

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
  adaptiveCornerCheck_split box_0010001 true check_00100010 check_00100011

private theorem check_001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 false check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half true true

private def box_0010010 : RayRectangle := box_001001.half false false

private def pw342 := cornerPower qLo qHi (12561573/33554432:ℚ) (2107109984680,2107109984705) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (37770075/33554432:ℚ) (12063236222009,12063236222027) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (29338789/33554432:ℚ) (8083221311610,8083221311624) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw0,pw91,![pw342,pw343,pw344,pw342]⟩

private def pw345 := cornerPower qLo qHi (3664345/8388608:ℚ) (2690910296878,2690910296905) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (8918567/8388608:ℚ) (11019660406133,11019660406144) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (6810073/8388608:ℚ) (7186219102493,7186219102512) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (2615769/8388608:ℚ) (1577122824390,1577122824412) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw7,pw91,![pw345,pw346,pw347,pw348]⟩

private def gap45Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw247.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw247 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw349 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0010010 : Fin 3 → ℚ := ![(179295/2097152:ℚ), (3932973/16777216:ℚ), (-4047589/4194304:ℚ)]

private def mixed_0010010 : ℚ := (-88975/524288:ℚ)

private def form_0010010 : CornerBilinear := cornerBilinearOf 1 shift_0010010 mixed_0010010

private theorem check_0010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010010) (cross:=mixed_0010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010010) (ps:=profiles) box_0010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt70 pt69 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw148,pw349,pw127,pw180] (by decide +kernel) (gx:=gap0Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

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

private def box_001010000 : RayRectangle := box_00101000.half false false

private theorem check_001010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010000 :=
  adaptiveCornerCheck_omitted (r:=box_001010000) (main:=1) ![⟨(5924903518724,5924903518747),
    (8451144436577,8451144436606),
    (8031758343689,8031758343724)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩,⟨(899171284973,899171284991),
    (5064145854069,5064145854135),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001010001 : RayRectangle := box_00101000.half false true

private theorem check_001010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010001 :=
  adaptiveCornerCheck_omitted (r:=box_001010001) (main:=1) ![⟨(5129342821721,5129342821747),
    (8031758343689,8031758343724),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩,⟨(1339159542896,1339159542917),
    (5634096291049,5634096291111),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101000 :=
  adaptiveCornerCheck_split box_00101000 false check_001010000 check_001010001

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

private def pw350 := cornerPower qLo qHi (3219403/33554432:ℚ) (243527783516,243527783525) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (30335029/33554432:ℚ) (8522557919970,8522557919982) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (24190923/33554432:ℚ) (5953616637728,5953616637752) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (9363509/33554432:ℚ) (1322627170867,1322627170888) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw22,pw298,![pw350,pw351,pw352,pw353]⟩

private def pw354 := cornerPower qLo qHi (5366671/16777216:ℚ) (1642176784636,1642176784659) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (15604849/16777216:ℚ) (8915312363691,8915312363701) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (11658127/16777216:ℚ) (5616057075459,5616057075484) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (924785/16777216:ℚ) (101167448238,101167448244) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw22,pw118,![pw354,pw355,pw356,pw357]⟩

private def pw358 := cornerPower qLo qHi (12870569/33554432:ℚ) (2189850448482,2189850448508) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (29072471/33554432:ℚ) (7967235256391,7967235256407) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (21259177/33554432:ℚ) (4851264726220,4851264726247) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (3906647/33554432:ℚ) (330926125505,330926125516) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw91,pw118,![pw358,pw359,pw360,pw361]⟩

private def gap46Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap46 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0010101 : Fin 3 → ℚ := ![(74827/2097152:ℚ), (861547/4194304:ℚ), (-3894145/4194304:ℚ)]

private def mixed_0010101 : ℚ := (-57451/262144:ℚ)

private def form_0010101 : CornerBilinear := cornerBilinearOf 1 shift_0010101 mixed_0010101

private theorem check_0010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010101) (cross:=mixed_0010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010101) (ps:=profiles) box_0010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt73 pt60 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw164,pw36,pw18,pw180] (by decide +kernel) (gx:=gap12Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel) hx hy)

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

private def pw362 := cornerPower qLo qHi (28096571/33554432:ℚ) (7547529613258,7547529613275) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (39012293/33554432:ℚ) (12698087311953,12698087311976) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw362,pw363,pw362,pw362]⟩

private def pw364 := cornerPower qLo qHi (3784069/4194304:ℚ) (8494754197790,8494754197802) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (4604539/4194304:ℚ) (11593981107833,11593981107847) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (3259781/4194304:ℚ) (6706436371257,6706436371278) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw364,pw365,pw366,pw366]⟩

private def gap47Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw100.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw100 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw367 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.1)

private def shift_001100 : Fin 3 → ℚ := ![(81519/2097152:ℚ), (3625577/16777216:ℚ), (-3893891/4194304:ℚ)]

private def mixed_001100 : ℚ := (-40087/524288:ℚ)

private def form_001100 : CornerBilinear := cornerBilinearOf 1 shift_001100 mixed_001100

private theorem check_001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001100) (cross:=mixed_001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001100) (ps:=profiles) box_001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt75 pt71 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw127,pw367,pw16,pw126] (by decide +kernel) (gx:=gap0Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel) hx hy)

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

private def box_010 : RayRectangle := box_01.half false false

private def box_0100 : RayRectangle := box_010.half true false

private def pw368 := cornerPower qLo qHi (19835663/33554432:ℚ) (4346583590640,4346583590668) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (22107377/33554432:ℚ) (5161604290586,5161604290612) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (45001487/33554432:ℚ) (15923781944105,15923781944158) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw118,pw0,![pw368,pw368,pw369,pw370]⟩

private def pw371 := cornerPower qLo qHi (4719401/16777216:ℚ) (1339523465628,1339523465649) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (12057815/16777216:ℚ) (5924273515865,5924273515889) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (8913705/16777216:ℚ) (3670046795677,3670046795705) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (7863511/16777216:ℚ) (3008731662926,3008731662953) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw118,pw298,![pw371,pw372,pw373,pw374]⟩

private def gap48Cap : ℚ := 4*(pw91.cert.values.hi)

private theorem gap48 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_uniform pw91 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw375 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_0100 : Fin 3 → ℚ := ![(-1385/2097152:ℚ), (785335/4194304:ℚ), (-6311807/8388608:ℚ)]

private def mixed_0100 : ℚ := (-126365/4194304:ℚ)

private def form_0100 : CornerBilinear := cornerBilinearOf 1 shift_0100 mixed_0100

private theorem check_0100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100) (cross:=mixed_0100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100) (ps:=profiles) box_0100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt60 pt77 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw16,pw110,pw375] (by decide +kernel) (gx:=gap36Cap) (gy:=gap48Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel) hx hy)

private def box_0101 : RayRectangle := box_010.half true true

private def box_01010 : RayRectangle := box_0101.half true false

private def pw376 := cornerPower qLo qHi (2583443/4194304:ℚ) (4639029927961,4639029927988) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (3708013/4194304:ℚ) (8225739207207,8225739207221) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (486291/4194304:ℚ) (328737818853,328737818864) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw91,pw91,![pw376,pw377,pw376,pw378]⟩

private def pw379 := cornerPower qLo qHi (25070295/33554432:ℚ) (6300266030848,6300266030871) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (25261353/33554432:ℚ) (6376535302342,6376535302364) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (16681687/33554432:ℚ) (3303301030654,3303301030682) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (95529/33554432:ℚ) (923200906,923200909) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw118,pw91,![pw379,pw380,pw381,pw382]⟩

private def gap49Cap : ℚ := 4*(pw118.cert.values.hi)

private theorem gap49 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_uniform pw118 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01010 : Fin 3 → ℚ := ![(-1385/2097152:ℚ), (785335/4194304:ℚ), (-3724281/4194304:ℚ)]

private def mixed_01010 : ℚ := (-205677/2097152:ℚ)

private def form_01010 : CornerBilinear := cornerBilinearOf 1 shift_01010 mixed_01010

private theorem check_01010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010) (cross:=mixed_01010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010) (ps:=profiles) box_01010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt79 pt78 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw127,pw61,pw138] (by decide +kernel) (gx:=gap36Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel) hx hy)

private def box_01011 : RayRectangle := box_0101.half true true

private theorem check_01011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01011 :=
  adaptiveCornerCheck_omitted (r:=box_01011) (main:=1) ![⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_split box_0101 true check_01010 check_01011

private theorem check_010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 true check_0100 check_0101

private def box_011 : RayRectangle := box_01.half false true

private def pw383 := cornerPower qLo qHi (40940065/33554432:ℚ) (13706879618374,13706879618406) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (26168799/33554432:ℚ) (6743382272415,6743382272435) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (15774241/33554432:ℚ) (3023061913650,3023061913678) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw118,pw0,![pw383,pw384,pw385,pw385]⟩

private def pw386 := cornerPower qLo qHi (15777029/33554432:ℚ) (3023908814913,3023908814940) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (17777403/33554432:ℚ) (3653743457023,3653743457050) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (49331461/33554432:ℚ) (18419661721424,18419661721503) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw298,pw0,![pw386,pw386,pw387,pw388]⟩

private def pw389 := cornerPower qLo qHi (45558247/33554432:ℚ) (16237162757119,16237162757175) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (21550617/33554432:ℚ) (4957095328243,4957095328269) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (12003815/33554432:ℚ) (1960759116512,1960759116537) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw298,pw0,![pw389,pw390,pw391,pw391]⟩

private def gap50Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap50 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw392 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw393 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def pw394 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (HlawkaLower.criticalCornerPowers.2.2.2.2.2.1.2.2.2.2.1)

private def shift_011 : Fin 3 → ℚ := ![(-18013/524288:ℚ), (1886607/16777216:ℚ), (-6945211/8388608:ℚ)]

private def mixed_011 : ℚ := (-139887/2097152:ℚ)

private def form_011 : CornerBilinear := cornerBilinearOf 1 shift_011 mixed_011

private theorem check_011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011) (cross:=mixed_011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011) (ps:=profiles) box_011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt77 pt81 pt82 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw392,pw38,pw393,pw394] (by decide +kernel) (gx:=gap41Cap) (gy:=gap50Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel) hx hy)

private theorem check_01 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 false check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw395 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw396 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt84 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw395,pw395,pw395,pw396]⟩

private def pw397 := cornerPower qLo qHi (33202345/16777216:ℚ) (29502602619490,29502602619708) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (352087/16777216:ℚ) (21893849357,21893849361) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw397,pw398,pw398,pw398]⟩

private def gap51Cap : ℚ := 4*(pw91.cert.values.hi)

private theorem gap51 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_uniform pw91 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw399 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(-3095045/33554432:ℚ), (1886607/16777216:ℚ), (-6945211/8388608:ℚ)]

private def mixed_1 : ℚ := (-5043409/33554432:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 1 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt82 pt83 pt84 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw399,pw61,pw89,pw399] (by decide +kernel) (gx:=gap51Cap) (gy:=gap50Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 1 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(259/3960:ℚ), (1181/2640:ℚ), (3859/7920:ℚ), (0:ℚ)], ![(259/4000:ℚ), (3543/8000:ℚ), (3859/8000:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (3581/7920:ℚ), (3859/7920:ℚ), (0:ℚ)], ![(3/50:ℚ), (3581/8000:ℚ), (3859/8000:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (1181/2640:ℚ), (433/880:ℚ), (0:ℚ)], ![(3/50:ℚ), (3543/8000:ℚ), (3897/8000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(3859/7920:ℚ), (1181/2640:ℚ), (259/3960:ℚ)], ![(4007337509/8388608000:ℚ), (3755753653/8388608000:ℚ), (312758419/4194304000:ℚ)], ![(3859/7920:ℚ), (3581/7920:ℚ), (2/33:ℚ)], ![(1002374361/2097152000:ℚ), (3793431041/8388608000:ℚ), (117135903/1677721600:ℚ)], ![(433/880:ℚ), (1181/2640:ℚ), (2/33:ℚ)], ![(4051225827/8388608000:ℚ), (3751702563/8388608000:ℚ), (58567961/838860800:ℚ)]]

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


end HlawkaExplicitHighZeroBox10101111Ray1
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox1001111Ray1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)]⟩,
  ⟨![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3975432039/8388608000:ℚ), (106009687/262144000:ℚ), (1020865977/8388608000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3974543759/8388608000:ℚ), (348585287/838860800:ℚ), (928211371/8388608000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(406717747/838860800:ℚ), (3393192299/8388608000:ℚ), (928238231/8388608000:ℚ)]⟩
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

private def pw4 := cornerPower qLo qHi (14611433/16777216:ℚ) (8032658824008,8032658824023) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (16708585/16777216:ℚ) (9935241139207,9935241139211) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (16845847/16777216:ℚ) (10064914009523,10064914009526) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw8 := cornerPower qLo qHi (7986147/8388608:ℚ) (9250323673207,9250323673215) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (8266781/8388608:ℚ) (9770797037354,9770797037358) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (8510435/8388608:ℚ) (10231158467054,10231158467058) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (28192721/33554432:ℚ) (7588507923991,7588507924008) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (32387025/33554432:ℚ) (9454207351274,9454207351280) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (32624687/33554432:ℚ) (9564402628857,9564402628863) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (30289873/33554432:ℚ) (8502459087080,8502459087092) (by decide +kernel)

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

private def shift_000000000 : Fin 3 → ℚ := ![(20713/1048576:ℚ), (3288923/16777216:ℚ), (-1649825/2097152:ℚ)]

private def mixed_000000000 : ℚ := (163/65536:ℚ)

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

private def pw22 := cornerPower qLo qHi (1810333/2097152:ℚ) (7920747362634,7920747362650) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (2072477/2097152:ℚ) (9814156802978,9814156802982) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (2089059/2097152:ℚ) (9938904686652,9938904686655) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (1843101/2097152:ℚ) (8149183100614,8149183100628) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw21,pw3,![pw22,pw23,pw24,pw25]⟩

private def pw26 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw27 := cornerPower qLo qHi (13548553/16777216:ℚ) (7126441353243,7126441353262) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (16694281/16777216:ℚ) (9921763728481,9921763728484) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (16598007/16777216:ℚ) (9831228951277,9831228951281) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (13810697/16777216:ℚ) (7346218733183,7346218733202) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw21,pw26,![pw27,pw28,pw29,pw30]⟩

private def pw31 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (28707791/33554432:ℚ) (7809416883711,7809416883727) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (32902095/33554432:ℚ) (9693621797431,9693621797436) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (33158193/33554432:ℚ) (9813481781543,9813481781548) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (29756367/33554432:ℚ) (8266326023862,8266326023875) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw31,pw3,![pw32,pw33,pw34,pw35]⟩

private def pw36 := cornerPower qLo qHi (209685/262144:ℚ) (7019434598044,7019434598064) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (258837/262144:ℚ) (9800792786605,9800792786609) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (257259/262144:ℚ) (9706259425956,9706259425961) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (217877/262144:ℚ) (7459028799024,7459028799042) (by decide +kernel)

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

private def shift_000000001001 : Fin 3 → ℚ := ![(6161/262144:ℚ), (3460507/16777216:ℚ), (-812653/1048576:ℚ)]

private def mixed_000000001001 : ℚ := (111/16384:ℚ)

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

private def pw45 := cornerPower qLo qHi (6244365/8388608:ℚ) (6263329226755,6263329226777) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (8341517/8388608:ℚ) (9911171404499,9911171404502) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (8173555/8388608:ℚ) (9596731609812,9596731609818) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (6506509/8388608:ℚ) (6685167313191,6685167313212) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw31,pw44,![pw45,pw46,pw47,pw48]⟩

private def pw49 := cornerPower qLo qHi (3057871/4194304:ℚ) (6060082919007,6060082919030) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (4106447/4194304:ℚ) (9670041942136,9670041942142) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (4020017/4194304:ℚ) (9349447504731,9349447504739) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (3320015/4194304:ℚ) (6903905383339,6903905383359) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw7,pw44,![pw49,pw50,pw51,pw52]⟩

private def pw53 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.1)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw16.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw54 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw54.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw54 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000000011 : Fin 3 → ℚ := ![(829/32768:ℚ), (1765473/8388608:ℚ), (-1615261/2097152:ℚ)]

private def mixed_0000000011 : ℚ := (289/32768:ℚ)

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

private def pw58 := cornerPower qLo qHi (5858517/8388608:ℚ) (5661100306691,5661100306715) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (7955669/8388608:ℚ) (9194432941816,9194432941824) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (7772971/8388608:ℚ) (8862030074721,8862030074731) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (6907093/8388608:ℚ) (7349160446230,7349160446248) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw3,pw44,![pw58,pw59,pw60,pw61]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw18.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw62 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.1)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw54.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw54 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw63 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def shift_00000001 : Fin 3 → ℚ := ![(12193/524288:ℚ), (1716237/8388608:ℚ), (-1631883/2097152:ℚ)]

private def mixed_00000001 : ℚ := (785/131072:ℚ)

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

private def pw64 := cornerPower qLo qHi (23/32:ℚ) (5924903518724,5924903518747) (HlawkaLower.criticalCornerPowers.2.2.2.2.2.2.1)

private def pw65 := cornerPower qLo qHi (24048731/33554432:ℚ) (5898246615197,5898246615221) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (33485915/33554432:ℚ) (9967654943677,9967654943680) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (32574373/33554432:ℚ) (9541034531591,9541034531597) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (25097307/33554432:ℚ) (6311028501877,6311028501899) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw31,pw64,![pw65,pw66,pw67,pw68]⟩

private def pw69 := cornerPower qLo qHi (61/64:ℚ) (9267301907931,9267301907939) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (24720211/33554432:ℚ) (6161395579636,6161395579659) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (33108819/33554432:ℚ) (9790331283065,9790331283069) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (32427181/33554432:ℚ) (9472793137658,9472793137665) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (26293075/33554432:ℚ) (6794210230924,6794210230944) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw69,pw44,![pw70,pw71,pw72,pw73]⟩

private def pw74 := cornerPower qLo qHi (11895797/16777216:ℚ) (5798602420015,5798602420039) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (16614389/16777216:ℚ) (9846612733191,9846612733195) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (16153611/16777216:ℚ) (9417311369909,9417311369915) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (12682229/16777216:ℚ) (6417834795888,6417834795910) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw69,pw64,![pw74,pw75,pw76,pw77]⟩

private def pw78 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private def gap8Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-61/64:ℚ) pw78.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-61/64:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw78 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw79 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def gap9Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-23/32:ℚ) pw79.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-23/32:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(23/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000001001000 : Fin 3 → ℚ := ![(7583/262144:ℚ), (1841199/8388608:ℚ), (-397497/524288:ℚ)]

private def mixed_0000001001000 : ℚ := (7/512:ℚ)

private def form_0000001001000 : CornerBilinear := cornerBilinearOf 1 shift_0000001001000 mixed_0000001001000

private theorem check_0000001001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000001001000) (cross:=mixed_0000001001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000001001000) (ps:=profiles) box_0000001001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt12 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw54,pw19,pw19,pw42] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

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

private def pw80 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw81 := cornerPower qLo qHi (22864689/33554432:ℚ) (5444646236039,5444646236064) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (33350449/33554432:ℚ) (9903818943929,9903818943933) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (32185551/33554432:ℚ) (9361160758045,9361160758052) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (24437553/33554432:ℚ) (6050107146895,6050107146918) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw69,pw80,![pw81,pw82,pw83,pw84]⟩

private def pw85 := cornerPower qLo qHi (22607695/33554432:ℚ) (5347971266126,5347971266152) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (33093455/33554432:ℚ) (9783131522799,9783131522803) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (31918257/33554432:ℚ) (9238241605739,9238241605747) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (24704847/33554432:ℚ) (6155327220872,6155327220895) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw7,pw80,![pw85,pw86,pw87,pw88]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (-61/64:ℚ) (-15/16:ℚ) pw16.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-61/64:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw89 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def gap11Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-11/16:ℚ) pw89.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw89 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000000100101 : Fin 3 → ℚ := ![(7889/262144:ℚ), (465201/2097152:ℚ), (-791757/1048576:ℚ)]

private def mixed_000000100101 : ℚ := (249/16384:ℚ)

private def form_000000100101 : CornerBilinear := cornerBilinearOf 1 shift_000000100101 mixed_000000100101

private theorem check_000000100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000100101) (cross:=mixed_000000100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000100101) (ps:=profiles) box_000000100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt15 pt9 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw54,pw19,pw41,pw42] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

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

private def pw90 := cornerPower qLo qHi (21/32:ℚ) (5129342821721,5129342821747) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (21939581/33554432:ℚ) (5099648502567,5099648502593) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (33473917/33554432:ℚ) (9961994986348,9961994986351) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (32062083/33554432:ℚ) (9304307631883,9304307631891) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (23512445/33554432:ℚ) (5691139289757,5691139289781) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw69,pw90,![pw91,pw92,pw93,pw94]⟩

private def pw95 := cornerPower qLo qHi (2710343/4194304:ℚ) (5005351798436,5005351798463) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (4152135/4194304:ℚ) (9841119116251,9841119116255) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (3974329/4194304:ℚ) (9181593822513,9181593822521) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (2972487/4194304:ℚ) (5794084194157,5794084194181) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw7,pw90,![pw95,pw96,pw97,pw98]⟩

private def pw99 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def gap12Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-21/32:ℚ) pw99.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-21/32:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw99 (B:=(21/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000001001110 : Fin 3 → ℚ := ![(2151/65536:ℚ), (3823589/16777216:ℚ), (-391243/524288:ℚ)]

private def mixed_0000001001110 : ℚ := (157/8192:ℚ)

private def form_0000001001110 : CornerBilinear := cornerBilinearOf 1 shift_0000001001110 mixed_0000001001110

private theorem check_0000001001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000001001110) (cross:=mixed_0000001001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000001001110) (ps:=profiles) box_0000001001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt17 pt16 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw19,pw41,pw54] (by decide +kernel) (gx:=gap10Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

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

private theorem check_0000001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001011 :=
  adaptiveCornerCheck_omitted (r:=box_0000001011) (main:=1) ![⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(4560896427484,4560896427511),
    (8031758343689,8031758343724),
    (6907329645557,6907329645606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101 :=
  adaptiveCornerCheck_split box_000000101 false check_0000001010 check_0000001011

private theorem check_00000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010 :=
  adaptiveCornerCheck_split box_00000010 true check_000000100 check_000000101

private def box_00000011 : RayRectangle := box_0000001.half false true

private def box_000000110 : RayRectangle := box_00000011.half true false

private def pw100 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw101 := cornerPower qLo qHi (20759713/33554432:ℚ) (4671862728232,4671862728259) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (33342625/33554432:ℚ) (9900136645025,9900136645028) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (31669087/33554432:ℚ) (9124197964060,9124197964068) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (22856865/33554432:ℚ) (5441693608053,5441693608079) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw7,pw100,![pw101,pw102,pw103,pw104]⟩

private def pw105 := cornerPower qLo qHi (19733285/33554432:ℚ) (4311080155318,4311080155345) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (32316197/33554432:ℚ) (9421458198146,9421458198153) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (30598363/33554432:ℚ) (8640115714128,8640115714139) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (23927589/33554432:ℚ) (5851224331820,5851224331844) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw3,pw100,![pw105,pw106,pw107,pw108]⟩

private def pw109 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def gap13Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw109.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw109 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw110 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_000000110 : Fin 3 → ℚ := ![(8627/262144:ℚ), (1904817/8388608:ℚ), (-1569023/2097152:ℚ)]

private def mixed_000000110 : ℚ := (309/16384:ℚ)

private def form_000000110 : CornerBilinear := cornerBilinearOf 1 shift_000000110 mixed_000000110

private theorem check_000000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000110) (cross:=mixed_000000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000110) (ps:=profiles) box_000000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt19 pt11 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw54,pw19,pw41,pw110] (by decide +kernel) (gx:=gap6Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_000000111 : RayRectangle := box_00000011.half true true

private def box_0000001110 : RayRectangle := box_000000111.half false false

private def box_00000011100 : RayRectangle := box_0000001110.half true false

private def box_000000111000 : RayRectangle := box_00000011100.half false false

private def box_0000001110000 : RayRectangle := box_000000111000.half true false

private theorem check_0000001110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001110000 :=
  adaptiveCornerCheck_omitted (r:=box_0000001110000) (main:=1) ![⟨(8908720203670,8908720203680),
    (9629511313651,9629511313660),
    (9535302314482,9535302314493)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4560896427484,4560896427511),
    (7596218781107,7596218781148),
    (7371682281898,7371682281942)⟩,⟨(5422711526804,5422711526829),
    (8138039096533,8138039096566),
    (7816141442623,7816141442661)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0000001110001 : RayRectangle := box_000000111000.half true true

private theorem check_0000001110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001110001 :=
  adaptiveCornerCheck_omitted (r:=box_0000001110001) (main:=1) ![⟨(8908720203670,8908720203680),
    (9629511313651,9629511313660),
    (9535302314482,9535302314493)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4195786660534,4195786660562),
    (7371682281898,7371682281942),
    (7142184228789,7142184228836)⟩,⟨(5032896847427,5032896847453),
    (7924470231221,7924470231258),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000000111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000111000 :=
  adaptiveCornerCheck_split box_000000111000 true check_0000001110000 check_0000001110001

private def box_000000111001 : RayRectangle := box_00000011100.half false true

private def pw111 := cornerPower qLo qHi (59/64:ℚ) (8790356821163,8790356821174) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (5125769/8388608:ℚ) (4580655103585,4580655103613) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (8271497/8388608:ℚ) (9779633100262,9779633100266) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (7850359/8388608:ℚ) (9002279103997,9002279104006) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (5781129/8388608:ℚ) (5543035212163,5543035212188) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw111,pw100,![pw112,pw113,pw114,pw115]⟩

private def pw116 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.1)

private def pw117 := cornerPower qLo qHi (4665917/8388608:ℚ) (3946628251954,3946628251982) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (8335933/8388608:ℚ) (9900657614443,9900657614447) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (7785923/8388608:ℚ) (8885446120358,8885446120368) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (5321277/8388608:ℚ) (4860646860971,4860646860998) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw111,pw116,![pw117,pw118,pw119,pw120]⟩

private def pw121 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (20246459/33554432:ℚ) (4490119902300,4490119902327) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (32829371/33554432:ℚ) (9659684415852,9659684415857) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (31133765/33554432:ℚ) (8880957574533,8880957574543) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (23392187/33554432:ℚ) (5645072943828,5645072943853) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw121,pw100,![pw122,pw123,pw124,pw125]⟩

private def pw126 := cornerPower qLo qHi (18407517/33554432:ℚ) (3861122745848,3861122745875) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (33087581/33554432:ℚ) (9780379410393,9780379410397) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (30875555/33554432:ℚ) (8764500940699,8764500940710) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (21553245/33554432:ℚ) (4958053464785,4958053464811) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw121,pw116,![pw126,pw127,pw128,pw129]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (-59/64:ℚ) (-29/32:ℚ) pw43.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-59/64:ℚ):ℝ) ((-29/32:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw130 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def gap15Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-9/16:ℚ) pw130.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-9/16:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw130 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000000111001 : Fin 3 → ℚ := ![(10187/262144:ℚ), (4020749/16777216:ℚ), (-381669/524288:ℚ)]

private def mixed_000000111001 : ℚ := (233/8192:ℚ)

private def form_000000111001 : CornerBilinear := cornerBilinearOf 1 shift_000000111001 mixed_000000111001

private theorem check_000000111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000111001) (cross:=mixed_000000111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000111001) (ps:=profiles) box_000000111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt22 pt23 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw19,pw16,pw79] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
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

private def pw131 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw132 := cornerPower qLo qHi (16577983/33554432:ℚ) (3270812383486,3270812383513) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (33355199/33554432:ℚ) (9906054737479,9906054737483) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (30607937/33554432:ℚ) (8644400938063,8644400938074) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (19723711/33554432:ℚ) (4307765506763,4307765506790) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw121,pw131,![pw132,pw133,pw134,pw135]⟩

private def pw136 := cornerPower qLo qHi (502095/1048576:ℚ) (3112481482554,3112481482582) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (1026383/1048576:ℚ) (9666627074173,9666627074178) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (939697/1048576:ℚ) (8404979332176,8404979332189) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (633167/1048576:ℚ) (4495353135128,4495353135155) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw3,pw131,![pw136,pw137,pw138,pw139]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw18.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw140 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap17Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw140.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw140 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000001111 : Fin 3 → ℚ := ![(22269/524288:ℚ), (515343/2097152:ℚ), (-1506625/2097152:ℚ)]

private def mixed_0000001111 : ℚ := (2231/65536:ℚ)

private def form_0000001111 : CornerBilinear := cornerBilinearOf 1 shift_0000001111 mixed_0000001111

private theorem check_0000001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000001111) (cross:=mixed_0000001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000001111) (ps:=profiles) box_0000001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt25 pt20 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw19,pw16,pw79] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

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

private def pw141 := cornerPower qLo qHi (28841823/33554432:ℚ) (7867284898538,7867284898553) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (29878433/33554432:ℚ) (8320136494723,8320136494736) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (37230431/33554432:ℚ) (11791204186393,11791204186409) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw44,pw0,![pw141,pw141,pw142,pw143]⟩

private def pw144 := cornerPower qLo qHi (10688325/16777216:ℚ) (4893821272418,4893821272445) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (14882629/16777216:ℚ) (8270241099668,8270241099682) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (14477499/16777216:ℚ) (7916270624219,7916270624234) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw44,pw44,![pw144,pw145,pw146,pw145]⟩

private def pw147 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.1)

private def shift_0000010 : Fin 3 → ℚ := ![(84365/2097152:ℚ), (3681625/16777216:ℚ), (-3181607/4194304:ℚ)]

private def mixed_0000010 : ℚ := (14877/524288:ℚ)

private def form_0000010 : CornerBilinear := cornerBilinearOf 1 shift_0000010 mixed_0000010

private theorem check_0000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000010) (cross:=mixed_0000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000010) (ps:=profiles) box_0000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt11 pt27 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw41,pw41,pw147] (by decide +kernel) (gx:=gap5Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_0000011 : RayRectangle := box_000001.half true true

private def pw148 := cornerPower qLo qHi (7012693/16777216:ℚ) (2509346425520,2509346425547) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (15401301/16777216:ℚ) (8731700911264,8731700911275) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (13958827/16777216:ℚ) (7471494926510,7471494926528) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (11206997/16777216:ℚ) (5275528896539,5275528896565) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw44,pw131,![pw148,pw149,pw150,pw151]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw140.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw140 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000011 : Fin 3 → ℚ := ![(43513/1048576:ℚ), (2019659/8388608:ℚ), (-382797/524288:ℚ)]

private def mixed_0000011 : ℚ := (3941/131072:ℚ)

private def form_0000011 : CornerBilinear := cornerBilinearOf 1 shift_0000011 mixed_0000011

private theorem check_0000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000011) (cross:=mixed_0000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000011) (ps:=profiles) box_0000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt26 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw19,pw16,pw43] (by decide +kernel) (gx:=gap5Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000001 :=
  adaptiveCornerCheck_split box_000001 true check_0000010 check_0000011

private theorem check_00000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000 :=
  adaptiveCornerCheck_split box_00000 false check_000000 check_000001

private def box_00001 : RayRectangle := box_0000.half false true

private def pw152 := cornerPower qLo qHi (24153925/33554432:ℚ) (5939191123245,5939191123269) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (26177723/33554432:ℚ) (6747027426190,6747027426211) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (40931141/33554432:ℚ) (13702144389948,13702144389980) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw131,pw0,![pw152,pw152,pw153,pw154]⟩

private def pw155 := cornerPower qLo qHi (311141/1048576:ℚ) (1457827552911,1457827552933) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (835429/1048576:ℚ) (6975566283351,6975566283371) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (737435/1048576:ℚ) (5723965505098,5723965505123) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw131,pw131,![pw155,pw156,pw157,pw156]⟩

private def pw158 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def gap19Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw140.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw140 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw159 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def shift_00001 : Fin 3 → ℚ := ![(372227/2097152:ℚ), (5636615/16777216:ℚ), (-4570757/8388608:ℚ)]

private def mixed_00001 : ℚ := (38689/131072:ℚ)

private def form_00001 : CornerBilinear := cornerBilinearOf 1 shift_00001 mixed_00001

private theorem check_00001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00001) (cross:=mixed_00001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00001) (ps:=profiles) box_00001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt29 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw16,pw43,pw159] (by decide +kernel) (gx:=gap18Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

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

private def pw160 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw161 := cornerPower qLo qHi (1555705/4194304:ℚ) (2076370694447,2076370694471) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (4177145/4194304:ℚ) (9935236426964,9935236426968) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (3687175/4194304:ℚ) (8152592676049,8152592676063) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (2079993/4194304:ℚ) (3290209429833,3290209429861) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw3,pw160,![pw161,pw162,pw163,pw164]⟩

private def pw165 := cornerPower qLo qHi (7522879/16777216:ℚ) (2804792830610,2804792830637) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (15911487/16777216:ℚ) (9194569407890,9194569407898) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (14497217/16777216:ℚ) (7933366126996,7933366127012) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (10668607/16777216:ℚ) (4879519632148,4879519632174) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw26,pw131,![pw165,pw166,pw167,pw168]⟩

private def pw169 := cornerPower qLo qHi (11432659/33554432:ℚ) (1814961211425,1814961211449) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (32404179/33554432:ℚ) (9462145253262,9462145253269) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (28413229/33554432:ℚ) (7682795406488,7682795406505) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (17724115/33554432:ℚ) (3636399944155,3636399944183) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw26,pw160,![pw169,pw170,pw171,pw172]⟩

private def pw173 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap20Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw173.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw173 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000100100 : Fin 3 → ℚ := ![(30249/524288:ℚ), (1131391/4194304:ℚ), (-704017/1048576:ℚ)]

private def mixed_000100100 : ℚ := (8301/131072:ℚ)

private def form_000100100 : CornerBilinear := cornerBilinearOf 1 shift_000100100 mixed_000100100

private theorem check_000100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100100) (cross:=mixed_000100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100100) (ps:=profiles) box_000100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt32 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw140,pw19,pw43,pw99] (by decide +kernel) (gx:=gap3Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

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

private def box_00010010110 : RayRectangle := box_0001001011.half true false

private theorem check_00010010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010010110 :=
  adaptiveCornerCheck_omitted (r:=box_00010010110) (main:=1) ![⟨(7416262031325,7416262031343),
    (9053944576526,9053944576545),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1840611287094,1840611287117),
    (5634096291049,5634096291111),
    (5064145854069,5064145854135)⟩,⟨(3499936163738,3499936163766),
    (7142184228789,7142184228836),
    (6419674209098,6419674209153)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010010111 : RayRectangle := box_0001001011.half true true

private theorem check_00010010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010010111 :=
  adaptiveCornerCheck_omitted (r:=box_00010010111) (main:=1) ![⟨(7416262031325,7416262031343),
    (9053944576526,9053944576545),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1339159542896,1339159542917),
    (5064145854069,5064145854135),
    (4444444444440,4444444444509)⟩,⟨(2851796025968,2851796025995),
    (6666666666663,6666666666715),
    (5904169184603,5904169184663)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001011 :=
  adaptiveCornerCheck_split box_0001001011 true check_00010010110 check_00010010111

private theorem check_000100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100101 :=
  adaptiveCornerCheck_split box_000100101 false check_0001001010 check_0001001011

private theorem check_00010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010010 :=
  adaptiveCornerCheck_split box_00010010 true check_000100100 check_000100101

private def box_00010011 : RayRectangle := box_0001001.half false true

private def pw174 := cornerPower qLo qHi (1972027/8388608:ℚ) (1007887281209,1007887281227) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (8263483/8388608:ℚ) (9764619540667,9764619540671) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (6940869/8388608:ℚ) (7406201812387,7406201812405) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (3544891/8388608:ℚ) (2553207491840,2553207491866) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw26,pw158,![pw174,pw175,pw176,pw177]⟩

private def pw178 := cornerPower qLo qHi (3447251/16777216:ℚ) (814215363045,814215363062) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (16030163/16777216:ℚ) (9303499511392,9303499511400) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (13329965/16777216:ℚ) (6945071004573,6945071004593) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (7641555/16777216:ℚ) (2875244858296,2875244858323) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw44,pw158,![pw178,pw179,pw180,pw181]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw54.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw54 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw182 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap22Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw182.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw182 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw183 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def shift_00010011 : Fin 3 → ℚ := ![(10217/131072:ℚ), (2469377/8388608:ℚ), (-653847/1048576:ℚ)]

private def mixed_00010011 : ℚ := (13383/131072:ℚ)

private def form_00010011 : CornerBilinear := cornerBilinearOf 1 shift_00010011 mixed_00010011

private theorem check_00010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010011) (cross:=mixed_00010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010011) (ps:=profiles) box_00010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt35 pt29 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw183,pw19,pw18,pw89] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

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

private def pw184 := cornerPower qLo qHi (749515/8388608:ℚ) (217529250027,217529250035) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (7040971/8388608:ℚ) (7576209243933,7576209243951) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (5541941/8388608:ℚ) (5183968658766,5183968658792) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (4943819/8388608:ℚ) (4325629118688,4325629118715) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw131,pw158,![pw184,pw185,pw186,pw187]⟩

private def pw188 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def shift_000110 : Fin 3 → ℚ := ![(235147/2097152:ℚ), (1342201/4194304:ℚ), (-604821/1048576:ℚ)]

private def mixed_000110 : ℚ := (10777/65536:ℚ)

private def form_000110 : CornerBilinear := cornerBilinearOf 1 shift_000110 mixed_000110

private theorem check_000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000110) (cross:=mixed_000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000110) (ps:=profiles) box_000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt36 pt31 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw188,pw41,pw110,pw42] (by decide +kernel) (gx:=gap18Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_000111 : RayRectangle := box_00011.half true true

private def box_0001110 : RayRectangle := box_000111.half false false

private def box_00011100 : RayRectangle := box_0001110.half true false

private def pw189 := cornerPower qLo qHi (3497737/33554432:ℚ) (277731972911,277731972921) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (32857865/33554432:ℚ) (9672976191713,9672976191718) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (25862391/33554432:ℚ) (6618666666890,6618666666912) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (11886345/33554432:ℚ) (1930433867228,1930433867253) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw44,pw62,![pw189,pw190,pw191,pw192]⟩

private def pw193 := cornerPower qLo qHi (2463007/16777216:ℚ) (477884847623,477884847635) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (15045919/16777216:ℚ) (8414521201768,8414521201781) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (12217057/16777216:ℚ) (6048757753311,6048757753335) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (8754463/16777216:ℚ) (3566673326816,3566673326844) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw100,pw158,![pw193,pw194,pw195,pw196]⟩

private def pw197 := cornerPower qLo qHi (1647497/33554432:ℚ) (84217539317,84217539323) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (31007625/33554432:ℚ) (8823995639231,8823995639241) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (23518327/33554432:ℚ) (5693396007318,5693396007343) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (14230409/33554432:ℚ) (2567733473461,2567733473488) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw100,pw62,![pw197,pw198,pw199,pw200]⟩

private def pw201 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap23Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw201.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw201 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw202 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw203 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_00011100 : Fin 3 → ℚ := ![(45645/262144:ℚ), (1621559/4194304:ℚ), (-590125/2097152:ℚ)]

private def mixed_00011100 : ℚ := (14781/32768:ℚ)

private def form_00011100 : CornerBilinear := cornerBilinearOf 1 shift_00011100 mixed_00011100

private theorem check_00011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011100) (cross:=mixed_00011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011100) (ps:=profiles) box_00011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt38 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw202,pw19,pw42,pw203] (by decide +kernel) (gx:=gap13Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_00011101 : RayRectangle := box_0001110.half true true

private theorem check_00011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011101 :=
  adaptiveCornerCheck_omitted (r:=box_00011101) (main:=1) ![⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩,⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001110 :=
  adaptiveCornerCheck_split box_0001110 true check_00011100 check_00011101

private def box_0001111 : RayRectangle := box_000111.half false true

private def pw204 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw205 := cornerPower qLo qHi (846567/33554432:ℚ) (29314977510,29314977514) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (32707865/33554432:ℚ) (9603080501338,9603080501344) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (21818087/33554432:ℚ) (5054961501059,5054961501086) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (11736345/33554432:ℚ) (1891965115809,1891965115833) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw100,pw204,![pw205,pw206,pw207,pw208]⟩

private def pw209 := cornerPower qLo qHi (2693837/33554432:ℚ) (183597189986,183597189994) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (30860595/33554432:ℚ) (8757771151672,8757771151683) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (19471053/33554432:ℚ) (4220632568546,4220632568574) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (14083379/33554432:ℚ) (2525811548216,2525811548242) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw131,pw204,![pw209,pw210,pw211,pw212]⟩

private def gap24Cap : ℚ := 4*(pw62.cert.values.hi)

private theorem gap24 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_uniform pw62 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw213 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def pw214 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0001111 : Fin 3 → ℚ := ![(124941/1048576:ℚ), (6694299/16777216:ℚ), (-1174857/4194304:ℚ)]

private def mixed_0001111 : ℚ := (20171/131072:ℚ)

private def form_0001111 : CornerBilinear := cornerBilinearOf 1 shift_0001111 mixed_0001111

private theorem check_0001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001111) (cross:=mixed_0001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001111) (ps:=profiles) box_0001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt41 pt37 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw213,pw19,pw54,pw214] (by decide +kernel) (gx:=gap17Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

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

private def pw215 := cornerPower qLo qHi (2901133/33554432:ℚ) (206488561316,206488561325) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (36455565/33554432:ℚ) (11404618112249,11404618112262) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (30653299/33554432:ℚ) (8664715160417,8664715160429) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw0,pw204,![pw215,pw216,pw217,pw215]⟩

private def pw218 := cornerPower qLo qHi (75419/33554432:ℚ) (634735442,634735445) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (37824155/33554432:ℚ) (12090623789428,12090623789447) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (29284709/33554432:ℚ) (8059618502354,8059618502368) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw0,pw62,![pw218,pw219,pw220,pw218]⟩

private def pw221 := cornerPower qLo qHi (9249/262144:ℚ) (49880283682,49880283687) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (271393/262144:ℚ) (10564951464201,10564951464208) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (220127/262144:ℚ) (7581484871260,7581484871277) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (42017/262144:ℚ) (549253368963,549253368977) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw3,pw204,![pw221,pw222,pw223,pw224]⟩

private def pw225 := cornerPower qLo qHi (1213377/33554432:ℚ) (51864926136,51864926141) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (36535359/33554432:ℚ) (11444207975070,11444207975083) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (26379201/33554432:ℚ) (6829517697843,6829517697863) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (2980927/33554432:ℚ) (215562257691,215562257699) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw3,pw62,![pw225,pw226,pw227,pw228]⟩

private def gap25Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap25 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw229 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (HlawkaLower.criticalCornerPowers.2.1.2.1)

private def pw230 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw231 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def shift_00100000 : Fin 3 → ℚ := ![(379891/2097152:ℚ), (5940261/16777216:ℚ), (1349579/1048576:ℚ)]

private def mixed_00100000 : ℚ := (428465/262144:ℚ)

private def form_00100000 : CornerBilinear := cornerBilinearOf 1 shift_00100000 mixed_00100000

private theorem check_00100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100000) (cross:=mixed_00100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100000) (ps:=profiles) box_00100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt44 pt45 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw229,pw230,pw16,pw231] (by decide +kernel) (gx:=gap1Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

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

private def pw232 := cornerPower qLo qHi (2515371/33554432:ℚ) (164695928369,164695928376) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (39427669/33554432:ℚ) (12913041344149,12913041344175) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (27681195/33554432:ℚ) (7371443115428,7371443115446) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw0,pw158,![pw232,pw233,pw234,pw232]⟩

private def pw235 := cornerPower qLo qHi (1501351/16777216:ℚ) (218063319872,218063319881) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (17373017/16777216:ℚ) (10568677831361,10568677831367) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (11987111/16777216:ℚ) (5869308876395,5869308876419) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (2692953/16777216:ℚ) (550505122130,550505122144) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw44,pw62,![pw235,pw236,pw237,pw238]⟩

private def pw239 := cornerPower qLo qHi (1594213/8388608:ℚ) (719473014326,719473014342) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (8891547/8388608:ℚ) (10966792476597,10966792476607) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (5788517/8388608:ℚ) (5554266850889,5554266850914) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (502939/8388608:ℚ) (115584370302,115584370308) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw44,pw158,![pw239,pw240,pw241,pw242]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw201.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw201 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw243 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.1)

private def shift_0010001 : Fin 3 → ℚ := ![(1899543/4194304:ℚ), (10264381/16777216:ℚ), (-1813539/1048576:ℚ)]

private def mixed_0010001 : ℚ := (-765/512:ℚ)

private def form_0010001 : CornerBilinear := cornerBilinearOf 1 shift_0010001 mixed_0010001

private theorem check_0010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010001) (cross:=mixed_0010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010001) (ps:=profiles) box_0010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt47 pt48 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw202,pw243,pw18,pw231] (by decide +kernel) (gx:=gap7Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 true check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half true true

private def pw244 := cornerPower qLo qHi (4642705/16777216:ℚ) (1305184970235,1305184970256) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (20523119/16777216:ℚ) (13763263156739,13763263156772) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (13031313/16777216:ℚ) (6700069985984,6700069986006) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw0,pw131,![pw244,pw245,pw246,pw244]⟩

private def pw247 := cornerPower qLo qHi (13504633/33554432:ℚ) (2363286969639,2363286969665) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (36827015/33554432:ℚ) (11589343583441,11589343583455) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (21893241/33554432:ℚ) (5082586952695,5082586952721) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (5116025/33554432:ℚ) (507429036180,507429036193) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw44,pw131,![pw247,pw248,pw249,pw250]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw182.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw182 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw251 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw252 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_001001 : Fin 3 → ℚ := ![(690565/4194304:ℚ), (219279/524288:ℚ), (-4006703/4194304:ℚ)]

private def mixed_001001 : ℚ := (-178871/524288:ℚ)

private def form_001001 : CornerBilinear := cornerBilinearOf 1 shift_001001 mixed_001001

private theorem check_001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001) (cross:=mixed_001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001) (ps:=profiles) box_001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt50 pt49 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw251,pw159,pw110,pw252] (by decide +kernel) (gx:=gap7Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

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

private def pw253 := cornerPower qLo qHi (2981661/4194304:ℚ) (5822452555674,5822452555698) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (5406947/4194304:ℚ) (14955778129069,14955778129112) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw253,pw254,pw253,pw253]⟩

private def pw255 := cornerPower qLo qHi (28372605/33554432:ℚ) (7665392625062,7665392625079) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (38736259/33554432:ℚ) (12555979540939,12555979540961) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (19983997/33554432:ℚ) (4398214395578,4398214395605) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw44,pw0,![pw255,pw256,pw257,pw257]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw140.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw140 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw258 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.1)

private def pw259 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def shift_00110 : Fin 3 → ℚ := ![(275175/4194304:ℚ), (99737/262144:ℚ), (-3689823/4194304:ℚ)]

private def mixed_00110 : ℚ := (-150047/1048576:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 1 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt52 pt51 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw258,pw259,pw79] (by decide +kernel) (gx:=gap7Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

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

private def pw260 := cornerPower qLo qHi (20042107/33554432:ℚ) (4418502102499,4418502102527) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (21900933/33554432:ℚ) (5085417547143,5085417547169) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (45207931/33554432:ℚ) (16039719081183,16039719081237) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw158,pw0,![pw260,pw260,pw261,pw262]⟩

private def pw263 := cornerPower qLo qHi (5504377/33554432:ℚ) (569820818372,569820818386) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (22281593/33554432:ℚ) (5226222255959,5226222255985) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (19661447/33554432:ℚ) (4286231835197,4286231835225) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (30670201/33554432:ℚ) (8672288792198,8672288792209) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw158,pw131,![pw263,pw264,pw265,pw266]⟩

private def pw267 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_01000 : Fin 3 → ℚ := ![(-149537/1048576:ℚ), (2951411/16777216:ℚ), (-6489439/8388608:ℚ)]

private def mixed_01000 : ℚ := (-340317/2097152:ℚ)

private def form_01000 : CornerBilinear := cornerBilinearOf 1 shift_01000 mixed_01000

private theorem check_01000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01000) (cross:=mixed_01000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01000) (ps:=profiles) box_01000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt31 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw54,pw42,pw259,pw267] (by decide +kernel) (gx:=gap22Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_01001 : RayRectangle := box_0100.half true true

private def pw268 := cornerPower qLo qHi (107011/524288:ℚ) (805659643858,805659643875) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (417277/524288:ℚ) (6963990140206,6963990140226) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (238083/524288:ℚ) (2861600672224,2861600672251) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (286205/524288:ℚ) (3831112694415,3831112694443) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw158,pw204,![pw268,pw269,pw270,pw271]⟩

private def gap29Cap : ℚ := 4*(pw158.cert.values.hi)

private theorem gap29 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_uniform pw158 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw272 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def shift_01001 : Fin 3 → ℚ := ![(39437/4194304:ℚ), (5773645/16777216:ℚ), (-3667205/8388608:ℚ)]

private def mixed_01001 : ℚ := (74317/524288:ℚ)

private def form_01001 : CornerBilinear := cornerBilinearOf 1 shift_01001 mixed_01001

private theorem check_01001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01001) (cross:=mixed_01001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01001) (ps:=profiles) box_01001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt42 pt55 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw272,pw16,pw79,pw16] (by decide +kernel) (gx:=gap22Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private theorem check_0100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_split box_0100 true check_01000 check_01001

private def box_0101 : RayRectangle := box_010.half false true

private def pw273 := cornerPower qLo qHi (15942287/33554432:ℚ) (3074264848745,3074264848773) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (17612145/33554432:ℚ) (3600056686441,3600056686469) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (49496719/33554432:ℚ) (18517557569295,18517557569374) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw204,pw0,![pw273,pw273,pw274,pw275]⟩

private def pw276 := cornerPower qLo qHi (2911469/8388608:ℚ) (1868902013076,1868902013100) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (5477139/8388608:ℚ) (5088223323945,5088223323971) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw204,pw204,![pw276,pw277,pw276,pw277]⟩

private def gap30Cap : ℚ := 4*(pw131.cert.values.hi)

private theorem gap30 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_uniform pw131 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw278 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (HlawkaLower.criticalCornerPowers.2.2.2.2.2.1.2.2.2.2.1)

private def shift_0101 : Fin 3 → ℚ := ![(-150717/1048576:ℚ), (1282835/4194304:ℚ), (-10810947/16777216:ℚ)]

private def mixed_0101 : ℚ := (-87169/524288:ℚ)

private def form_0101 : CornerBilinear := cornerBilinearOf 1 shift_0101 mixed_0101

private theorem check_0101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101) (cross:=mixed_0101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101) (ps:=profiles) box_0101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt56 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw42,pw99,pw278] (by decide +kernel) (gx:=gap24Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def box_011000 : RayRectangle := box_01100.half true false

private def box_0110000 : RayRectangle := box_011000.half false false

private def box_01100000 : RayRectangle := box_0110000.half true false

private def pw279 := cornerPower qLo qHi (1524309/8388608:ℚ) (670116031079,670116031094) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (7912875/8388608:ℚ) (9116168263321,9116168263329) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (4670037/8388608:ℚ) (3952153064561,3952153064589) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (2669995/8388608:ℚ) (1629255561500,1629255561522) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw131,pw62,![pw279,pw280,pw281,pw282]⟩

private def pw283 := cornerPower qLo qHi (2359917/16777216:ℚ) (446572754167,446572754179) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (14417299/16777216:ℚ) (7864161501521,7864161501536) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (8651373/16777216:ℚ) (3500334386400,3500334386428) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (8125843/16777216:ℚ) (3169364787578,3169364787605) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw160,pw204,![pw283,pw284,pw285,pw286]⟩

private def pw287 := cornerPower qLo qHi (8249379/33554432:ℚ) (1082024172898,1082024172917) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (29499357/33554432:ℚ) (8153449970971,8153449970985) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (16637987/33554432:ℚ) (3289596138878,3289596138906) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (12722141/33554432:ℚ) (2149958813991,2149958814016) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw160,pw62,![pw287,pw288,pw289,pw290]⟩

private def shift_01100000 : Fin 3 → ℚ := ![(71155/2097152:ℚ), (5979391/16777216:ℚ), (-1810831/2097152:ℚ)]

private def mixed_01100000 : ℚ := (-63073/131072:ℚ)

private def form_01100000 : CornerBilinear := cornerBilinearOf 1 shift_01100000 mixed_01100000

private theorem check_01100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100000) (cross:=mixed_01100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100000) (ps:=profiles) box_01100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt59 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw182,pw41,pw214,pw140] (by decide +kernel) (gx:=gap20Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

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

private def pw291 := cornerPower qLo qHi (11879727/33554432:ℚ) (1928730604603,1928730604627) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (30063313/33554432:ℚ) (8401882429256,8401882429269) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (16074031/33554432:ℚ) (3114628247315,3114628247343) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (9091793/33554432:ℚ) (1262313443319,1262313443340) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw160,pw158,![pw291,pw292,pw293,pw294]⟩

private def pw295 := cornerPower qLo qHi (14157407/33554432:ℚ) (2546886945677,2546886945703) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (27785633/33554432:ℚ) (7415572101729,7415572101747) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (11008417/33554432:ℚ) (1709379514668,1709379514691) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw158,pw158,![pw295,pw296,pw295,pw297]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw182.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw182 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap32Cap : ℚ := 4*(pw62.cert.values.hi)

private theorem gap32 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_uniform pw62 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0110001 : Fin 3 → ℚ := ![(-15859/1048576:ℚ), (1417693/4194304:ℚ), (-3412019/4194304:ℚ)]

private def mixed_0110001 : ℚ := (-74405/262144:ℚ)

private def form_0110001 : CornerBilinear := cornerBilinearOf 1 shift_0110001 mixed_0110001

private theorem check_0110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110001) (cross:=mixed_0110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110001) (ps:=profiles) box_0110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt62 pt56 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw188,pw43,pw203,pw130] (by decide +kernel) (gx:=gap31Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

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

private def pw298 := cornerPower qLo qHi (5394287/8388608:ℚ) (4966771342435,4966771342462) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (7188625/8388608:ℚ) (7829565488082,7829565488098) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (3297135/8388608:ℚ) (2276215793360,2276215793386) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (897169/8388608:ℚ) (289263484439,289263484448) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw158,pw131,![pw298,pw299,pw300,pw301]⟩

private def pw302 := cornerPower qLo qHi (6586985/8388608:ℚ) (6816694401621,6816694401641) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (5995927/8388608:ℚ) (5872990122127,5872990122151) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (2392681/8388608:ℚ) (1369318095327,1369318095349) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (1801623/8388608:ℚ) (873381257467,873381257485) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw204,pw131,![pw302,pw303,pw304,pw305]⟩

private def gap33Cap : ℚ := 4*(pw158.cert.values.hi)

private theorem gap33 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_uniform pw158 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01110 : Fin 3 → ℚ := ![(-150717/1048576:ℚ), (1282835/4194304:ℚ), (-394591/524288:ℚ)]

private def mixed_01110 : ℚ := (6595/524288:ℚ)

private def form_01110 : CornerBilinear := cornerBilinearOf 1 shift_01110 mixed_01110

private theorem check_01110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01110) (cross:=mixed_01110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01110) (ps:=profiles) box_01110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt64 pt58 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw18,pw183,pw99] (by decide +kernel) (gx:=gap24Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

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

private def pw306 := cornerPower qLo qHi (41776097/33554432:ℚ) (14153163226460,14153163226496) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (25332767/33554432:ℚ) (6405130250774,6405130250796) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (8221665/33554432:ℚ) (1076268358715,1076268358734) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw204,pw0,![pw306,pw307,pw308,pw308]⟩

private def pw309 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw310 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt67 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw309,pw309,pw309,pw310]⟩

private def pw311 := cornerPower qLo qHi (65165707/33554432:ℚ) (28634915342626,28634915342832) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (1943157/33554432:ℚ) (109400126810,109400126816) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw311,pw312,pw312,pw312]⟩

private def gap34Cap : ℚ := 4*(pw131.cert.values.hi)

private theorem gap34 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_uniform pw131 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap35Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap35 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw313 := cornerPower (2-qHi) (2-qLo) (32/63:ℚ) (7549181744902,7549181744960) (by decide +kernel)

private def pw314 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(-2901735/16777216:ℚ), (3860311/16777216:ℚ), (-1510247/2097152:ℚ)]

private def mixed_1 : ℚ := (-3710659/16777216:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 1 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt66 pt67 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw313,pw259,pw203,pw314] (by decide +kernel) (gx:=gap34Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 1 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)], ![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(3975432039/8388608000:ℚ), (106009687/262144000:ℚ), (1020865977/8388608000:ℚ)], ![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(3974543759/8388608000:ℚ), (348585287/838860800:ℚ), (928211371/8388608000:ℚ)], ![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)], ![(406717747/838860800:ℚ), (3393192299/8388608000:ℚ), (928238231/8388608000:ℚ)]]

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


end HlawkaExplicitHighZeroBox1001111Ray1
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(259/3960:ℚ), (1181/2640:ℚ), (3859/7920:ℚ), (0:ℚ)], ![(259/4000:ℚ), (3543/8000:ℚ), (3859/8000:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (3581/7920:ℚ), (3859/7920:ℚ), (0:ℚ)], ![(3/50:ℚ), (3581/8000:ℚ), (3859/8000:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (1181/2640:ℚ), (433/880:ℚ), (0:ℚ)], ![(3/50:ℚ), (3543/8000:ℚ), (3897/8000:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(3859/7920:ℚ), (1181/2640:ℚ), (259/3960:ℚ)], ![(4007337509/8388608000:ℚ), (3755753653/8388608000:ℚ), (312758419/4194304000:ℚ)], ![(3859/7920:ℚ), (3581/7920:ℚ), (2/33:ℚ)], ![(1002374361/2097152000:ℚ), (3793431041/8388608000:ℚ), (117135903/1677721600:ℚ)], ![(433/880:ℚ), (1181/2640:ℚ), (2/33:ℚ)], ![(4051225827/8388608000:ℚ), (3751702563/8388608000:ℚ), (58567961/838860800:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)], ![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(3975432039/8388608000:ℚ), (106009687/262144000:ℚ), (1020865977/8388608000:ℚ)], ![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(3974543759/8388608000:ℚ), (348585287/838860800:ℚ), (928211371/8388608000:ℚ)], ![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)], ![(406717747/838860800:ℚ), (3393192299/8388608000:ℚ), (928238231/8388608000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  refine ⟨?_,?_⟩
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox10101111Ray1.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox1001111Ray1.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj

#print axioms solution

