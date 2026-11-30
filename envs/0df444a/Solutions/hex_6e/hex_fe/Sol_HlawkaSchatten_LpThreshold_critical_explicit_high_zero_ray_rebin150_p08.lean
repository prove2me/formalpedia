-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p08
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:51:14.912501+00:00
-- url     : https://prove2.me/submissions/9f70f86c-beb9-45bc-8e1a-2ec1957de065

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

namespace HlawkaExplicitHighZeroBox10101110Ray1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(139/1980:ℚ), (1181/2640:ℚ), (3821/7920:ℚ), (0:ℚ)],![(3821/7920:ℚ), (1181/2640:ℚ), (139/1980:ℚ)]⟩,
  ⟨![(139/2000:ℚ), (3543/8000:ℚ), (3821/8000:ℚ), (1/100:ℚ)],![(3980134131/8388608000:ℚ), (3742997933/8388608000:ℚ), (20796123/262144000:ℚ)]⟩,
  ⟨![(2/33:ℚ), (329/720:ℚ), (3821/7920:ℚ), (0:ℚ)],![(3821/7920:ℚ), (329/720:ℚ), (2/33:ℚ)]⟩,
  ⟨![(3/50:ℚ), (3619/8000:ℚ), (3821/8000:ℚ), (1/100:ℚ)],![(3980245521/8388608000:ℚ), (3822521829/8388608000:ℚ), (11716813/167772160:ℚ)]⟩,
  ⟨![(259/3960:ℚ), (1181/2640:ℚ), (3859/7920:ℚ), (0:ℚ)],![(3859/7920:ℚ), (1181/2640:ℚ), (259/3960:ℚ)]⟩,
  ⟨![(259/4000:ℚ), (3543/8000:ℚ), (3859/8000:ℚ), (1/100:ℚ)],![(1002064191/2097152000:ℚ), (3754690473/8388608000:ℚ), (625660763/8388608000:ℚ)]⟩,
  ⟨![(2/33:ℚ), (3581/7920:ℚ), (3859/7920:ℚ), (0:ℚ)],![(3859/7920:ℚ), (3581/7920:ℚ), (2/33:ℚ)]⟩,
  ⟨![(3/50:ℚ), (3581/8000:ℚ), (3859/8000:ℚ), (1/100:ℚ)],![(4020089069/8388608000:ℚ), (1891339023/4194304000:ℚ), (117168177/1677721600:ℚ)]⟩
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

private def pw1 := cornerPower qLo qHi (32092029/33554432:ℚ) (9318085078817,9318085078825) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (35016835/33554432:ℚ) (10699527451978,10699527451986) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw4 := cornerPower qLo qHi (6072871/8388608:ℚ) (5992890572064,5992890572087) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (8170023/8388608:ℚ) (9590159615943,9590159615949) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (8607193/8388608:ℚ) (10416135770044,10416135770050) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw8 := cornerPower qLo qHi (30086277/33554432:ℚ) (8412056700163,8412056700176) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (32828283/33554432:ℚ) (9659177023340,9659177023346) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (34280581/33554432:ℚ) (10345165165200,10345165165205) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (11143997/16777216:ℚ) (5228602080532,5228602080558) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (15338301/16777216:ℚ) (8675157659343,8675157659354) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (16118979/16777216:ℚ) (9385331154774,9385331154781) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (13241149/16777216:ℚ) (6871871197908,6871871197929) (by decide +kernel)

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

private def shift_0000000 : Fin 3 → ℚ := ![(3139/65536:ℚ), (1693433/16777216:ℚ), (-3588145/4194304:ℚ)]

private def mixed_0000000 : ℚ := (1131/262144:ℚ)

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

private def pw24 := cornerPower qLo qHi (10209153/16777216:ℚ) (4550674252963,4550674252990) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (16500609/16777216:ℚ) (9739949237055,9739949237060) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (17053823/16777216:ℚ) (10262570988065,10262570988070) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw23,![pw24,pw25,pw26,pw24]⟩

private def pw27 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw28 := cornerPower qLo qHi (23289697/33554432:ℚ) (5605922022666,5605922022691) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (31678305/33554432:ℚ) (9128407670594,9128407670602) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (33333407/33554432:ℚ) (9895798920415,9895798920419) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (25386849/33554432:ℚ) (6426816681761,6426816681783) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw27,pw3,![pw28,pw29,pw30,pw31]⟩

private def pw32 := cornerPower qLo qHi (9709137/16777216:ℚ) (4202514008632,4202514008659) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (16000593/16777216:ℚ) (9276313575964,9276313575971) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (16505263/16777216:ℚ) (9744303733242,9744303733246) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (10757713/16777216:ℚ) (4944271708143,4944271708170) (by decide +kernel)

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

private def shift_000000100 : Fin 3 → ℚ := ![(57319/1048576:ℚ), (123095/1048576:ℚ), (-873973/1048576:ℚ)]

private def mixed_000000100 : ℚ := (1755/131072:ℚ)

private def form_000000100 : CornerBilinear := cornerBilinearOf 1 shift_000000100 mixed_000000100

private theorem check_000000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000100) (cross:=mixed_000000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000100) (ps:=profiles) box_000000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw20,pw22,pw39] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_000000101 : RayRectangle := box_00000010.half true true

private def pw40 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw41 := cornerPower qLo qHi (8284667/16777216:ℚ) (3268108160174,3268108160202) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (16673275/16777216:ℚ) (9901983849643,9901983849647) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (16881157/16777216:ℚ) (10098372012524,10098372012527) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw40,![pw41,pw42,pw43,pw41]⟩

private def pw44 := cornerPower qLo qHi (7786237/16777216:ℚ) (2962004695694,2962004695721) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (16174845/16777216:ℚ) (9436939323576,9436939323583) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (16331011/16777216:ℚ) (9581756323794,9581756323800) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (8834813/16777216:ℚ) (3618697058456,3618697058484) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw27,pw40,![pw44,pw45,pw46,pw47]⟩

private def pw48 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw48.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw48 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw49 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def shift_000000101 : Fin 3 → ℚ := ![(16101/262144:ℚ), (1101955/8388608:ℚ), (-425267/524288:ℚ)]

private def mixed_000000101 : ℚ := (793/32768:ℚ)

private def form_000000101 : CornerBilinear := cornerBilinearOf 1 shift_000000101 mixed_000000101

private theorem check_000000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000101) (cross:=mixed_000000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000101) (ps:=profiles) box_000000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt7 pt6 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw38,pw20,pw22,pw49] (by decide +kernel) (gx:=gap2Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_00000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010 :=
  adaptiveCornerCheck_split box_00000010 true check_000000100 check_000000101

private def box_00000011 : RayRectangle := box_0000001.half false true

private def pw50 := cornerPower qLo qHi (7288089/16777216:ℚ) (2667320523411,2667320523437) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (15676697/16777216:ℚ) (8980459412092,8980459412102) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (15780583/16777216:ℚ) (9074965584966,9074965584975) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (9385241/16777216:ℚ) (3982487582242,3982487582269) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw7,pw40,![pw50,pw51,pw52,pw53]⟩

private def gap5Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw16.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap6Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw48.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw48 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw54 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def pw55 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_00000011 : Fin 3 → ℚ := ![(31547/524288:ℚ), (1066507/8388608:ℚ), (-1720907/2097152:ℚ)]

private def mixed_00000011 : ℚ := (5407/262144:ℚ)

private def form_00000011 : CornerBilinear := cornerBilinearOf 1 shift_00000011 mixed_00000011

private theorem check_00000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000011) (cross:=mixed_00000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000011) (ps:=profiles) box_00000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt8 pt3 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw54,pw19,pw20,pw55] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_0000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001 :=
  adaptiveCornerCheck_split box_0000001 false check_00000010 check_00000011

private theorem check_000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000 :=
  adaptiveCornerCheck_split box_000000 true check_0000000 check_0000001

private def box_000001 : RayRectangle := box_00000.half false true

private def pw56 := cornerPower qLo qHi (13755529/16777216:ℚ) (7299762231010,7299762231029) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (15604599/16777216:ℚ) (8915085985826,8915085985836) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (17949833/16777216:ℚ) (11130216658983,11130216658994) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw56,pw56,pw57,pw58]⟩

private def pw59 := cornerPower qLo qHi (12585647/33554432:ℚ) (2113514020178,2113514020203) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (29362863/33554432:ℚ) (8093736419622,8093736419636) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (29357393/33554432:ℚ) (8091346775041,8091346775056) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (20974255/33554432:ℚ) (4748618125551,4748618125578) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw3,pw40,![pw59,pw60,pw61,pw62]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw18.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw63 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def gap8Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw48.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw48 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw64 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw65 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_000001 : Fin 3 → ℚ := ![(691309/2097152:ℚ), (3001197/8388608:ℚ), (-3028675/8388608:ℚ)]

private def mixed_000001 : ℚ := (36543/65536:ℚ)

private def form_000001 : CornerBilinear := cornerBilinearOf 1 shift_000001 mixed_000001

private theorem check_000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000001) (cross:=mixed_000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000001) (ps:=profiles) box_000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt9 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw37,pw20,pw65] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_00000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000 :=
  adaptiveCornerCheck_split box_00000 false check_000000 check_000001

private def box_00001 : RayRectangle := box_0000.half false true

private def pw66 := cornerPower qLo qHi (11748859/16777216:ℚ) (5685490503709,5685490503734) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (13416965/16777216:ℚ) (7017051266725,7017051266744) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (20137467/16777216:ℚ) (13355608072397,13355608072426) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw40,pw0,![pw66,pw66,pw67,pw68]⟩

private def pw69 := cornerPower qLo qHi (506617/2097152:ℚ) (1052342589844,1052342589863) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (1555193/2097152:ℚ) (6225863110797,6225863110820) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (1590535/2097152:ℚ) (6451595309170,6451595309192) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw40,pw40,![pw69,pw70,pw71,pw70]⟩

private def pw72 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw73 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.1)

private def shift_00001 : Fin 3 → ℚ := ![(-375953/2097152:ℚ), (-200589/8388608:ℚ), (-1984027/2097152:ℚ)]

private def mixed_00001 : ℚ := (-466435/2097152:ℚ)

private def form_00001 : CornerBilinear := cornerBilinearOf 1 shift_00001 mixed_00001

private theorem check_00001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00001) (cross:=mixed_00001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00001) (ps:=profiles) box_00001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt11 pt12 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw72,pw64,pw37,pw73] (by decide +kernel) (gx:=gap6Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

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

private def box_0001000000000 : RayRectangle := box_000100000000.half false false

private theorem check_0001000000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000000000 :=
  adaptiveCornerCheck_omitted (r:=box_0001000000000) (main:=1) ![⟨(9938158176039,9938158176042),
    (10000000000000,10000000000000),
    (9954225439315,9954225439319)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3009222285514,3009222285541),
    (6666666666663,6666666666715),
    (6165745954114,6165745954171)⟩,⟨(3049064919164,3049064919191),
    (6727404127041,6727404127093),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001000000001 : RayRectangle := box_000100000000.half false true

private def pw74 := cornerPower qLo qHi (127/128:ℚ) (9876458053070,9876458053074) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (16444699/33554432:ℚ) (3229231150184,3229231150211) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (33221915/33554432:ℚ) (9843389592663,9843389592667) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (33624805/33554432:ℚ) (10033261467701,10033261467705) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (16706843/33554432:ℚ) (3311199814528,3311199814556) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw74,pw40,![pw75,pw76,pw77,pw78]⟩

private def pw79 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw80 := cornerPower qLo qHi (14531833/33554432:ℚ) (2654470366875,2654470366902) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (33406201/33554432:ℚ) (9930072775432,9930072775436) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (33440519/33554432:ℚ) (9946246005137,9946246005140) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (14793977/33554432:ℚ) (2730765375308,2730765375335) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw74,pw79,![pw80,pw81,pw82,pw83]⟩

private def pw84 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (8160035/16777216:ℚ) (3190527978379,3190527978407) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (16548643/16777216:ℚ) (9784926593792,9784926593797) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (16743645/16777216:ℚ) (9968303664338,9968303664342) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (8422179/16777216:ℚ) (3354501335893,3354501335921) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw84,pw40,![pw85,pw86,pw87,pw88]⟩

private def pw89 := cornerPower qLo qHi (7203747/16777216:ℚ) (2618562108642,2618562108669) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (16640931/16777216:ℚ) (9871556265232,9871556265235) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (16651357/16777216:ℚ) (9881360738950,9881360738954) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (7465891/16777216:ℚ) (2771191629490,2771191629517) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw84,pw79,![pw89,pw90,pw91,pw92]⟩

private def pw93 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw94 := cornerPower (2-qHi) (2-qLo) (64/63:ℚ) (10065575659940,10065575659944) (by decide +kernel)

private def gap9Cap : ℚ := cornerBlendUpper qHi (-127/128:ℚ) (-63/64:ℚ) pw94.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-127/128:ℚ):ℝ) ((-63/64:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw94 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw95 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def gap10Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-7/16:ℚ) pw95.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-7/16:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw95 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw96 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0001000000001 : Fin 3 → ℚ := ![(8763/131072:ℚ), (149109/1048576:ℚ), (-206865/262144:ℚ)]

private def mixed_0001000000001 : ℚ := (145/4096:ℚ)

private def form_0001000000001 : CornerBilinear := cornerBilinearOf 1 shift_0001000000001 mixed_0001000000001

private theorem check_0001000000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001000000001) (cross:=mixed_0001000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001000000001) (ps:=profiles) box_0001000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt15 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw48,pw20,pw22,pw96] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_000100000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000000 :=
  adaptiveCornerCheck_split box_000100000000 false check_0001000000000 check_0001000000001

private def box_000100000001 : RayRectangle := box_00010000000.half false true

private def pw97 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (8035419/16777216:ℚ) (3113647687497,3113647687524) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (16424027/16777216:ℚ) (9668398831248,9668398831254) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (16606117/16777216:ℚ) (9838843668303,9838843668307) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (8559707/16777216:ℚ) (3441733819709,3441733819737) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw97,pw40,![pw98,pw99,pw100,pw101]⟩

private def pw102 := cornerPower qLo qHi (14158853/33554432:ℚ) (2547299257898,2547299257924) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (33033221/33554432:ℚ) (9754923986146,9754923986150) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (33027067/33554432:ℚ) (9752043765330,9752043765334) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (15207429/33554432:ℚ) (2852710818766,2852710818793) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw97,pw79,![pw102,pw103,pw104,pw105]⟩

private def pw106 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.1)

private def gap11Cap : ℚ := cornerBlendUpper qHi (-63/64:ℚ) (-31/32:ℚ) pw19.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-63/64:ℚ):ℝ) ((-31/32:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000100000001 : Fin 3 → ℚ := ![(2205/32768:ℚ), (1196463/8388608:ℚ), (-826767/1048576:ℚ)]

private def mixed_000100000001 : ℚ := (591/16384:ℚ)

private def form_000100000001 : CornerBilinear := cornerBilinearOf 1 shift_000100000001 mixed_000100000001

private theorem check_000100000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100000001) (cross:=mixed_000100000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100000001) (ps:=profiles) box_000100000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt17 pt18 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw48,pw20,pw20,pw96] (by decide +kernel) (gx:=gap11Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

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

private def pw107 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw108 := cornerPower qLo qHi (3126099/8388608:ℚ) (2091928836864,2091928836889) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (8368979/8388608:ℚ) (9962937915700,9962937915703) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (8277165/8388608:ℚ) (9790256763690,9790256763694) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (3257171/8388608:ℚ) (2232642570502,2232642570528) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw84,pw107,![pw108,pw109,pw110,pw111]⟩

private def pw112 := cornerPower qLo qHi (12256541/33554432:ℚ) (2026590396128,2026590396153) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (33228061/33554432:ℚ) (9846275982967,9846275982971) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (32832227/33554432:ℚ) (9661016367995,9661016368001) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (13305117/33554432:ℚ) (2308187701297,2308187701322) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw97,pw107,![pw112,pw113,pw114,pw115]⟩

private def pw116 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap12Cap : ℚ := cornerBlendUpper qHi (-7/16:ℚ) (-3/8:ℚ) pw116.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-7/16:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw116 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw117 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def shift_000100000011 : Fin 3 → ℚ := ![(19005/262144:ℚ), (2545267/16777216:ℚ), (-201251/262144:ℚ)]

private def mixed_000100000011 : ℚ := (393/8192:ℚ)

private def form_000100000011 : CornerBilinear := cornerBilinearOf 1 shift_000100000011 mixed_000100000011

private theorem check_000100000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100000011) (cross:=mixed_000100000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100000011) (ps:=profiles) box_000100000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt20 pt19 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw20,pw20,pw117] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_00010000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000001 :=
  adaptiveCornerCheck_split box_00010000001 false check_000100000010 check_000100000011

private theorem check_0001000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000000 :=
  adaptiveCornerCheck_split box_0001000000 true check_00010000000 check_00010000001

private def box_0001000001 : RayRectangle := box_000100000.half false true

private def pw118 := cornerPower qLo qHi (5880527/16777216:ℚ) (1898282273013,1898282273037) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (16366287/16777216:ℚ) (9614581312489,9614581312494) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (16139569/16777216:ℚ) (9404339731794,9404339731801) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (6929103/16777216:ℚ) (2462104253213,2462104253239) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw27,pw107,![pw118,pw119,pw120,pw121]⟩

private def pw122 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.1)

private def gap13Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw37.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw37 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap14Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw116.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw116 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001000001 : Fin 3 → ℚ := ![(4679/65536:ℚ), (1249165/8388608:ℚ), (-813979/1048576:ℚ)]

private def mixed_0001000001 : ℚ := (2877/65536:ℚ)

private def form_0001000001 : CornerBilinear := cornerBilinearOf 1 shift_0001000001 mixed_0001000001

private theorem check_0001000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001000001) (cross:=mixed_0001000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001000001) (ps:=profiles) box_0001000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt21 pt8 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw48,pw20,pw20,pw96] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_000100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000 :=
  adaptiveCornerCheck_split box_000100000 false check_0001000000 check_0001000001

private def box_000100001 : RayRectangle := box_00010000.half true true

private def box_0001000010 : RayRectangle := box_000100001.half false false

private def box_00010000100 : RayRectangle := box_0001000010.half true false

private def box_000100001000 : RayRectangle := box_00010000100.half false false

private theorem check_000100001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100001000 :=
  adaptiveCornerCheck_omitted (r:=box_000100001000) (main:=1) ![⟨(9876458053070,9876458053074),
    (10000000000000,10000000000000),
    (9908301040253,9908301040258)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1840611287094,1840611287117),
    (5634096291049,5634096291111),
    (5064145854069,5064145854135)⟩,⟨(1907352913248,1907352913272),
    (5770253977045,5770253977105),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000100001001 : RayRectangle := box_00010000100.half false true

private def box_0001000010010 : RayRectangle := box_000100001001.half true false

private def box_00010000100100 : RayRectangle := box_0001000010010.half false false

private theorem check_00010000100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000100100 :=
  adaptiveCornerCheck_omitted (r:=box_00010000100100) (main:=1) ![⟨(9692210209335,9692210209340),
    (9908301040253,9908301040258),
    (9862225117251,9862225117256)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1974967839573,1974967839597),
    (5634096291049,5634096291111),
    (5354505562457,5354505562521)⟩,⟨(2147774384999,2147774385024),
    (5837484050566,5837484050626),
    (5495562684031,5495562684094)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010000100101 : RayRectangle := box_0001000010010.half false true

private def pw123 := cornerPower qLo qHi (125/128:ℚ) (9631079216065,9631079216070) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (12380459/33554432:ℚ) (2059161465150,2059161465175) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (33351979/33554432:ℚ) (9904539084464,9904539084467) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (32970453/33554432:ℚ) (9725561775100,9725561775105) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (13166891/33554432:ℚ) (2270296567147,2270296567172) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw123,pw107,![pw124,pw125,pw126,pw127]⟩

private def pw128 := cornerPower qLo qHi (11/32:ℚ) (1840611287094,1840611287117) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (11433283/33554432:ℚ) (1815118222618,1815118222642) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (33453379/33554432:ℚ) (9952309108760,9952309108763) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (32869053/33554432:ℚ) (9678196972688,9678196972694) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (12219715/33554432:ℚ) (2016947896779,2016947896803) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw123,pw128,![pw129,pw130,pw131,pw132]⟩

private def pw133 := cornerPower qLo qHi (2827403/8388608:ℚ) (1784098164831,1784098164855) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (8332427/8388608:ℚ) (9894058475095,9894058475099) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (8182645/8388608:ℚ) (9613653016175,9613653016181) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (3089547/8388608:ℚ) (2053293551032,2053293551057) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw97,pw128,![pw133,pw134,pw135,pw136]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (-125/128:ℚ) (-31/32:ℚ) pw19.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-125/128:ℚ):ℝ) ((-31/32:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw137 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap16Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-11/32:ℚ) pw137.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-11/32:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw137 (B:=(11/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw138 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_00010000100101 : Fin 3 → ℚ := ![(5059/65536:ℚ), (2672313/16777216:ℚ), (-392013/524288:ℚ)]

private def mixed_00010000100101 : ℚ := (247/4096:ℚ)

private def form_00010000100101 : CornerBilinear := cornerBilinearOf 1 shift_00010000100101 mixed_00010000100101

private theorem check_00010000100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010000100101) (cross:=mixed_00010000100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010000100101) (ps:=profiles) box_00010000100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt24 pt21 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw116,pw20,pw20,pw138] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_0001000010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000010010 :=
  adaptiveCornerCheck_split box_0001000010010 false check_00010000100100 check_00010000100101

private def box_0001000010011 : RayRectangle := box_000100001001.half true true

private theorem check_0001000010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000010011 :=
  adaptiveCornerCheck_omitted (r:=box_0001000010011) (main:=1) ![⟨(9631079216065,9631079216070),
    (9908301040253,9908301040258),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1709780940572,1709780940595),
    (5354505562457,5354505562521),
    (5064145854069,5064145854135)⟩,⟨(1907352913248,1907352913272),
    (5634096291049,5634096291111),
    (5210760961746,5210760961811)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000100001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100001001 :=
  adaptiveCornerCheck_split box_000100001001 true check_0001000010010 check_0001000010011

private theorem check_00010000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000100 :=
  adaptiveCornerCheck_split box_00010000100 false check_000100001000 check_000100001001

private def box_00010000101 : RayRectangle := box_0001000010.half true true

private def box_000100001010 : RayRectangle := box_00010000101.half false false

private theorem check_000100001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100001010 :=
  adaptiveCornerCheck_omitted (r:=box_000100001010) (main:=1) ![⟨(9876458053070,9876458053074),
    (10000000000000,10000000000000),
    (9908301040253,9908301040258)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1339159542896,1339159542917),
    (5064145854069,5064145854135),
    (4444444444440,4444444444509)⟩,⟨(1398595553510,1398595553531),
    (5210760961746,5210760961811),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000100001011 : RayRectangle := box_00010000101.half false true

private def box_0001000010110 : RayRectangle := box_000100001011.half true false

private theorem check_0001000010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000010110 :=
  adaptiveCornerCheck_omitted (r:=box_0001000010110) (main:=1) ![⟨(9631079216065,9631079216070),
    (9908301040253,9908301040258),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1458978784957,1458978784979),
    (5064145854069,5064145854135),
    (4761456152524,4761456152591)⟩,⟨(1645709407092,1645709407115),
    (5354505562457,5354505562521),
    (4914454854596,4914454854663)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001000010111 : RayRectangle := box_000100001011.half true true

private theorem check_0001000010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000010111 :=
  adaptiveCornerCheck_omitted (r:=box_0001000010111) (main:=1) ![⟨(9631079216065,9631079216070),
    (9908301040253,9908301040258),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1223172958066,1223172958086),
    (4761456152524,4761456152591),
    (4444444444440,4444444444509)⟩,⟨(1398595553510,1398595553531),
    (5064145854069,5064145854135),
    (4604886430369,4604886430437)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000100001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100001011 :=
  adaptiveCornerCheck_split box_000100001011 true check_0001000010110 check_0001000010111

private theorem check_00010000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000101 :=
  adaptiveCornerCheck_split box_00010000101 false check_000100001010 check_000100001011

private theorem check_0001000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000010 :=
  adaptiveCornerCheck_split box_0001000010 true check_00010000100 check_00010000101

private def box_0001000011 : RayRectangle := box_000100001.half false true

private def box_00010000110 : RayRectangle := box_0001000011.half true false

private def pw139 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw140 := cornerPower qLo qHi (10365909/33554432:ℚ) (1553972281800,1553972281822) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (33434581/33554432:ℚ) (9943446876768,9943446876771) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (32625707/33554432:ℚ) (9564876581152,9564876581158) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (11414485/33554432:ℚ) (1810390460048,1810390460072) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw97,pw139,![pw140,pw141,pw142,pw143]⟩

private def pw144 := cornerPower qLo qHi (9872657/33554432:ℚ) (1438415363929,1438415363950) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (32941329/33554432:ℚ) (9711948971955,9711948971960) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (32070383/33554432:ℚ) (9308125512037,9308125512045) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (11969809/33554432:ℚ) (1951962425178,1951962425203) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw27,pw139,![pw144,pw145,pw146,pw147]⟩

private def pw148 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def gap17Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-5/16:ℚ) pw148.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw148 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010000110 : Fin 3 → ℚ := ![(42211/524288:ℚ), (1372789/8388608:ℚ), (-772771/1048576:ℚ)]

private def mixed_00010000110 : ℚ := (2235/32768:ℚ)

private def form_00010000110 : CornerBilinear := cornerBilinearOf 1 shift_00010000110 mixed_00010000110

private theorem check_00010000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010000110) (cross:=mixed_00010000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010000110) (ps:=profiles) box_00010000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt26 pt22 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw116,pw20,pw20,pw95] (by decide +kernel) (gx:=gap13Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_00010000111 : RayRectangle := box_0001000011.half true true

private def box_000100001110 : RayRectangle := box_00010000111.half false false

private def box_0001000011100 : RayRectangle := box_000100001110.half true false

private def pw149 := cornerPower qLo qHi (9/32:ℚ) (1339159542896,1339159542917) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (4712909/16777216:ℚ) (1336604115750,1336604115771) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (16771533/16777216:ℚ) (9994631737788,9994631737791) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (16258611/16777216:ℚ) (9514516623704,9514516623711) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (5237197/16777216:ℚ) (1579827605830,1579827605853) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw97,pw149,![pw150,pw151,pw152,pw153]⟩

private def pw154 := cornerPower qLo qHi (61/64:ℚ) (9267301907931,9267301907939) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (10119225/33554432:ℚ) (1495768349392,1495768349414) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (33187897/33554432:ℚ) (9827419123472,9827419123476) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (32348103/33554432:ℚ) (9436205569163,9436205569170) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (11692089/33554432:ℚ) (1880669968285,1880669968309) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw154,pw139,![pw155,pw156,pw157,pw158]⟩

private def pw159 := cornerPower qLo qHi (1147479/4194304:ℚ) (1281741903985,1281741904006) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (4162135/4194304:ℚ) (9878711314922,9878711314926) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (4029865/4194304:ℚ) (9385775049443,9385775049450) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (1344087/4194304:ℚ) (1646872519800,1646872519823) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw154,pw149,![pw159,pw160,pw161,pw162]⟩

private def pw163 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private def gap18Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-61/64:ℚ) pw163.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-61/64:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw163 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw164 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def gap19Cap : ℚ := cornerBlendUpper qHi (-5/16:ℚ) (-9/32:ℚ) pw164.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-5/16:ℚ):ℝ) ((-9/32:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw164 (B:=(9/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001000011100 : Fin 3 → ℚ := ![(2805/32768:ℚ), (2880567/16777216:ℚ), (-372527/524288:ℚ)]

private def mixed_0001000011100 : ℚ := (349/4096:ℚ)

private def form_0001000011100 : CornerBilinear := cornerBilinearOf 1 shift_0001000011100 mixed_0001000011100

private theorem check_0001000011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001000011100) (cross:=mixed_0001000011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001000011100) (ps:=profiles) box_0001000011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt28 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw148,pw20,pw20,pw116] (by decide +kernel) (gx:=gap18Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_0001000011101 : RayRectangle := box_000100001110.half true true

private def box_00010000111010 : RayRectangle := box_0001000011101.half false false

private theorem check_00010000111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000111010 :=
  adaptiveCornerCheck_omitted (r:=box_00010000111010) (main:=1) ![⟨(9448544411521,9448544411527),
    (9815995952123,9815995952130),
    (9769611793167,9769611793174)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1223172958066,1223172958086),
    (4761456152524,4761456152591),
    (4444444444440,4444444444509)⟩,⟨(1489522334540,1489522334562),
    (5137824490438,5137824490504),
    (4761456152524,4761456152591)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010000111011 : RayRectangle := box_0001000011101.half false true

private def pw165 := cornerPower qLo qHi (123/128:ℚ) (9387986332496,9387986332503) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (1162851/4194304:ℚ) (1309063143180,1309063143201) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (4177507/4194304:ℚ) (9936601127070,9936601127073) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (4047261/4194304:ℚ) (9450072786863,9450072786869) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (1326691/4194304:ℚ) (1613217419046,1613217419069) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw165,pw149,![pw166,pw167,pw168,pw169]⟩

private def pw170 := cornerPower qLo qHi (8367209/33554432:ℚ) (1106622047136,1106622047155) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (33533033/33554432:ℚ) (9989893947352,9989893947355) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (32265111/33554432:ℚ) (9397863312402,9397863312409) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (9677929/33554432:ℚ) (1393708101020,1393708101042) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw165,pw63,![pw170,pw171,pw172,pw173]⟩

private def pw174 := cornerPower qLo qHi (2061163/8388608:ℚ) (1081041639091,1081041639110) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (8352619/8388608:ℚ) (9932086948139,9932086948142) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (8031381/8388608:ℚ) (9333504249143,9333504249150) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (2454379/8388608:ℚ) (1425702795266,1425702795287) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw154,pw63,![pw174,pw175,pw176,pw177]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (-123/128:ℚ) (-61/64:ℚ) pw163.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-123/128:ℚ):ℝ) ((-61/64:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw163 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw178 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap21Cap : ℚ := cornerBlendUpper qHi (-9/32:ℚ) (-1/4:ℚ) pw178.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((-9/32:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw178 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010000111011 : Fin 3 → ℚ := ![(11867/131072:ℚ), (1498709/8388608:ℚ), (-179887/262144:ℚ)]

private def mixed_00010000111011 : ℚ := (419/4096:ℚ)

private def form_00010000111011 : CornerBilinear := cornerBilinearOf 1 shift_00010000111011 mixed_00010000111011

private theorem check_00010000111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010000111011) (cross:=mixed_00010000111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010000111011) (ps:=profiles) box_00010000111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt32 pt30 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw164,pw20,pw19,pw137] (by decide +kernel) (gx:=gap20Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_0001000011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000011101 :=
  adaptiveCornerCheck_split box_0001000011101 false check_00010000111010 check_00010000111011

private theorem check_000100001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100001110 :=
  adaptiveCornerCheck_split box_000100001110 true check_0001000011100 check_0001000011101

private def box_000100001111 : RayRectangle := box_00010000111.half false true

private def pw179 := cornerPower qLo qHi (7999673/33554432:ℚ) (1030574195548,1030574195567) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (33165497/33554432:ℚ) (9816908196839,9816908196843) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (31846215/33554432:ℚ) (9205214690171,9205214690179) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (10096825/33554432:ℚ) (1490523865689,1490523865711) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw27,pw63,![pw179,pw180,pw181,pw182]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (-61/64:ℚ) (-15/16:ℚ) pw37.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((-61/64:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw37 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap23Cap : ℚ := cornerBlendUpper qHi (-5/16:ℚ) (-1/4:ℚ) pw178.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((-5/16:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw178 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000100001111 : Fin 3 → ℚ := ![(23521/262144:ℚ), (2967573/16777216:ℚ), (-182267/262144:ℚ)]

private def mixed_000100001111 : ℚ := (1589/16384:ℚ)

private def form_000100001111 : CornerBilinear := cornerBilinearOf 1 shift_000100001111 mixed_000100001111

private theorem check_000100001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100001111) (cross:=mixed_000100001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100001111) (ps:=profiles) box_000100001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt33 pt27 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw148,pw20,pw19,pw116] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_00010000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000111 :=
  adaptiveCornerCheck_split box_00010000111 false check_000100001110 check_000100001111

private theorem check_0001000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000011 :=
  adaptiveCornerCheck_split box_0001000011 true check_00010000110 check_00010000111

private theorem check_000100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100001 :=
  adaptiveCornerCheck_split box_000100001 false check_0001000010 check_0001000011

private theorem check_00010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000 :=
  adaptiveCornerCheck_split box_00010000 true check_000100000 check_000100001

private def box_00010001 : RayRectangle := box_0001000.half false true

private def pw183 := cornerPower qLo qHi (3510869/16777216:ℚ) (838159398303,838159398320) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (16093781/16777216:ℚ) (9362087817854,9362087817861) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (15363499/16777216:ℚ) (8697756895533,8697756895544) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (5608021/16777216:ℚ) (1760759647903,1760759647927) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw7,pw63,![pw183,pw184,pw185,pw186]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw178.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw178 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw187 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def shift_00010001 : Fin 3 → ℚ := ![(44501/524288:ℚ), (1405239/8388608:ℚ), (-1551541/2097152:ℚ)]

private def mixed_00010001 : ℚ := (18361/262144:ℚ)

private def form_00010001 : CornerBilinear := cornerBilinearOf 1 shift_00010001 mixed_00010001

private theorem check_00010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010001) (cross:=mixed_00010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010001) (ps:=profiles) box_00010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt34 pt9 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw117,pw20,pw20,pw187] (by decide +kernel) (gx:=gap5Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_0001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000 :=
  adaptiveCornerCheck_split box_0001000 false check_00010000 check_00010001

private def box_0001001 : RayRectangle := box_000100.half false true

private def pw188 := cornerPower qLo qHi (2539125/16777216:ℚ) (501503519163,501503519176) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (15122037/16777216:ℚ) (8482091952130,8482091952143) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (14238091/16777216:ℚ) (7709792397180,7709792397196) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (6733429/16777216:ℚ) (2352818057663,2352818057689) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw3,pw63,![pw188,pw189,pw190,pw191]⟩

private def shift_0001001 : Fin 3 → ℚ := ![(200707/2097152:ℚ), (2969399/16777216:ℚ), (-3030835/4194304:ℚ)]

private def mixed_0001001 : ℚ := (47043/524288:ℚ)

private def form_0001001 : CornerBilinear := cornerBilinearOf 1 shift_0001001 mixed_0001001

private theorem check_0001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001001) (cross:=mixed_0001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001001) (ps:=profiles) box_0001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt35 pt11 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw19,pw19,pw49] (by decide +kernel) (gx:=gap7Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100 :=
  adaptiveCornerCheck_split box_000100 false check_0001000 check_0001001

private def box_000101 : RayRectangle := box_00010.half true true

private def box_0001010 : RayRectangle := box_000101.half false false

private def box_00010100 : RayRectangle := box_0001010.half true false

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

private def box_000101000010 : RayRectangle := box_00010100001.half false false

private def box_0001010000100 : RayRectangle := box_000101000010.half true false

private theorem check_0001010000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010000100 :=
  adaptiveCornerCheck_omitted (r:=box_0001010000100) (main:=1) ![⟨(9387986332496,9387986332503),
    (9815995952123,9815995952130),
    (9723070854223,9723070854231)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1003074095170,1003074095188),
    (4444444444440,4444444444509),
    (4110497302741,4110497302810)⟩,⟨(1280681587941,1280681587962),
    (4914454854596,4914454854663),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001010000101 : RayRectangle := box_000101000010.half true true

private theorem check_0001010000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010000101 :=
  adaptiveCornerCheck_omitted (r:=box_0001010000101) (main:=1) ![⟨(9387986332496,9387986332503),
    (9815995952123,9815995952130),
    (9723070854223,9723070854231)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(799522910413,799522910430),
    (4110497302741,4110497302810),
    (3756064194031,3756064194101)⟩,⟨(1056582897622,1056582897641),
    (4604886430369,4604886430437),
    (4110497302741,4110497302810)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000101000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101000010 :=
  adaptiveCornerCheck_split box_000101000010 true check_0001010000100 check_0001010000101

private def box_000101000011 : RayRectangle := box_00010100001.half false true

private def box_0001010000110 : RayRectangle := box_000101000011.half true false

private def pw192 := cornerPower qLo qHi (7/32:ℚ) (899171284973,899171284991) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw193 := cornerPower qLo qHi (3657155/16777216:ℚ) (894182180199,894182180216) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (16764355/16777216:ℚ) (9987852792788,9987852792791) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (16003645/16777216:ℚ) (9279118151174,9279118151181) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (4443587/16777216:ℚ) (1217582776979,1217582776999) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw154,pw192,![pw193,pw194,pw195,pw196]⟩

private def pw197 := cornerPower qLo qHi (883797/4194304:ℚ) (847379905869,847379905886) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (4160597/4194304:ℚ) (9872926193003,9872926193007) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (3965867/4194304:ℚ) (9150628496527,9150628496536) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (1145941/4194304:ℚ) (1279020074929,1279020074950) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw27,pw192,![pw197,pw198,pw199,pw200]⟩

private def pw201 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def gap25Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-7/32:ℚ) pw201.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-7/32:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw201 (B:=(7/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001010000110 : Fin 3 → ℚ := ![(25525/262144:ℚ), (3145373/16777216:ℚ), (-342309/524288:ℚ)]

private def mixed_0001010000110 : ℚ := (1045/8192:ℚ)

private def form_0001010000110 : CornerBilinear := cornerBilinearOf 1 shift_0001010000110 mixed_0001010000110

private theorem check_0001010000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001010000110) (cross:=mixed_0001010000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001010000110) (ps:=profiles) box_0001010000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt37 pt34 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw178,pw20,pw19,pw148] (by decide +kernel) (gx:=gap22Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_0001010000111 : RayRectangle := box_000101000011.half true true

private theorem check_0001010000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010000111 :=
  adaptiveCornerCheck_omitted (r:=box_0001010000111) (main:=1) ![⟨(9147194757498,9147194757506),
    (9723070854223,9723070854231),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(799522910413,799522910430),
    (4110497302741,4110497302810),
    (3756064194031,3756064194101)⟩,⟨(1166645387911,1166645387931),
    (4761456152524,4761456152591),
    (4279782806063,4279782806133)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000101000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101000011 :=
  adaptiveCornerCheck_split box_000101000011 true check_0001010000110 check_0001010000111

private theorem check_00010100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100001 :=
  adaptiveCornerCheck_split box_00010100001 false check_000101000010 check_000101000011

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
  adaptiveCornerCheck_split box_0001010001 false check_00010100010 check_00010100011

private theorem check_000101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101000 :=
  adaptiveCornerCheck_split box_000101000 true check_0001010000 check_0001010001

private def box_000101001 : RayRectangle := box_00010100.half false true

private def box_0001010010 : RayRectangle := box_000101001.half false false

private def box_00010100100 : RayRectangle := box_0001010010.half true false

private def pw202 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw203 := cornerPower qLo qHi (3073477/16777216:ℚ) (678797296163,678797296178) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (16704965/16777216:ℚ) (9931829691016,9931829691019) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (15800891/16777216:ℚ) (9093482621992,9093482622001) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (4122053/16777216:ℚ) (1080928171113,1080928171132) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw27,pw202,![pw203,pw204,pw205,pw206]⟩

private def pw207 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (7510287/33554432:ℚ) (932451829820,932451829838) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (32676111/33554432:ℚ) (9588308053939,9588308053945) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (31287025/33554432:ℚ) (8950348132254,8950348132264) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (10656015/33554432:ℚ) (1623464875896,1623464875919) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw207,pw63,![pw208,pw209,pw210,pw211]⟩

private def pw212 := cornerPower qLo qHi (2831295/16777216:ℚ) (595997393328,595997393342) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (16462783/16777216:ℚ) (9704584148318,9704584148323) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (15518785/16777216:ℚ) (8837505868742,8837505868752) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (4404159/16777216:ℚ) (1200503927339,1200503927359) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw207,pw202,![pw212,pw213,pw214,pw215]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-29/32:ℚ) pw64.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-29/32:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw64 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw216 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def gap27Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-3/16:ℚ) pw216.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw216 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010100100 : Fin 3 → ℚ := ![(27495/262144:ℚ), (3287073/16777216:ℚ), (-653483/1048576:ℚ)]

private def mixed_00010100100 : ℚ := (2511/16384:ℚ)

private def form_00010100100 : CornerBilinear := cornerBilinearOf 1 shift_00010100100 mixed_00010100100

private theorem check_00010100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010100100) (cross:=mixed_00010100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010100100) (ps:=profiles) box_00010100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt39 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw178,pw20,pw19,pw137] (by decide +kernel) (gx:=gap26Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_00010100101 : RayRectangle := box_0001010010.half true true

private def box_000101001010 : RayRectangle := box_00010100101.half false false

private def box_0001010010100 : RayRectangle := box_000101001010.half true false

private theorem check_0001010010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010010100 :=
  adaptiveCornerCheck_omitted (r:=box_0001010010100) (main:=1) ![⟨(8908720203670,8908720203680),
    (9629511313651,9629511313660),
    (9535302314482,9535302314493)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(613537095697,613537095711),
    (3756064194031,3756064194101),
    (3376097236044,3376097236114)⟩,⟨(1056582897622,1056582897641),
    (4604886430369,4604886430437),
    (4110497302741,4110497302810)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001010010101 : RayRectangle := box_000101001010.half true true

private theorem check_0001010010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010010101 :=
  adaptiveCornerCheck_omitted (r:=box_0001010010101) (main:=1) ![⟨(8908720203670,8908720203680),
    (9629511313651,9629511313660),
    (9535302314482,9535302314493)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(446386514298,446386514310),
    (3376097236044,3376097236114),
    (2962962962958,2962962963027)⟩,⟨(848807304047,848807304064),
    (4279782806063,4279782806133),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000101001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101001010 :=
  adaptiveCornerCheck_split box_000101001010 true check_0001010010100 check_0001010010101

private def box_000101001011 : RayRectangle := box_00010100101.half false true

private def pw217 := cornerPower qLo qHi (59/64:ℚ) (8790356821163,8790356821174) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (184519/1048576:ℚ) (636872599094,636872599109) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (1036487/1048576:ℚ) (9817887320743,9817887320747) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (978745/1048576:ℚ) (8965231466857,8965231466867) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (266439/1048576:ℚ) (1140102648782,1140102648802) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw217,pw202,![pw218,pw219,pw220,pw221]⟩

private def pw222 := cornerPower qLo qHi (4084349/33554432:ℚ) (355099800609,355099800620) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (33444477/33554432:ℚ) (9948111937954,9948111937957) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (31042947/33554432:ℚ) (8839932607552,8839932607562) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (6705789/33554432:ℚ) (779176258870,779176258887) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw217,pw17,![pw222,pw223,pw224,pw225]⟩

private def pw226 := cornerPower qLo qHi (961631/8388608:ℚ) (322890438227,322890438238) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (8301663/8388608:ℚ) (9836222870930,9836222870934) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (7689121/8388608:ℚ) (8710989454713,8710989454724) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (1748063/8388608:ℚ) (832587761327,832587761344) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw207,pw17,![pw226,pw227,pw228,pw229]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (-59/64:ℚ) (-29/32:ℚ) pw64.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((-59/64:ℚ):ℝ) ((-29/32:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw64 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw230 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap29Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-1/8:ℚ) pw230.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw230 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000101001011 : Fin 3 → ℚ := ![(32705/262144:ℚ), (1842073/8388608:ℚ), (-65537/131072:ℚ)]

private def mixed_000101001011 : ℚ := (4193/16384:ℚ)

private def form_000101001011 : CornerBilinear := cornerBilinearOf 1 shift_000101001011 mixed_000101001011

private theorem check_000101001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101001011) (cross:=mixed_000101001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101001011) (ps:=profiles) box_000101001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt43 pt41 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw216,pw20,pw37,pw164] (by decide +kernel) (gx:=gap28Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private theorem check_00010100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100101 :=
  adaptiveCornerCheck_split box_00010100101 false check_000101001010 check_000101001011

private theorem check_0001010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010010 :=
  adaptiveCornerCheck_split box_0001010010 true check_00010100100 check_00010100101

private def box_0001010011 : RayRectangle := box_000101001.half false true

private def pw231 := cornerPower qLo qHi (3372915/33554432:ℚ) (262187746251,262187746260) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (32733043/33554432:ℚ) (9614799657801,9614799657806) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (30181517/33554432:ℚ) (8454301558432,8454301558445) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (7567219/33554432:ℚ) (943679926300,943679926318) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw7,pw17,![pw231,pw232,pw233,pw234]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw16.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap31Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw230.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw230 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001010011 : Fin 3 → ℚ := ![(65619/524288:ℚ), (228661/1048576:ℚ), (-1133351/2097152:ℚ)]

private def mixed_0001010011 : ℚ := (3735/16384:ℚ)

private def form_0001010011 : CornerBilinear := cornerBilinearOf 1 shift_0001010011 mixed_0001010011

private theorem check_0001010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001010011) (cross:=mixed_0001010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001010011) (ps:=profiles) box_0001010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt44 pt35 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw178,pw20,pw37,pw137] (by decide +kernel) (gx:=gap30Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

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

private def box_00010101010 : RayRectangle := box_0001010101.half false false

private theorem check_00010101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010101010 :=
  adaptiveCornerCheck_omitted (r:=box_00010101010) (main:=1) ![⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩,⟨(613537095697,613537095711),
    (4110497302741,4110497302810),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010101011 : RayRectangle := box_0001010101.half false true

private def box_000101010110 : RayRectangle := box_00010101011.half true false

private def pw235 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (HlawkaLower.criticalCornerPowers.2.2.2.1.1)

private def pw236 := cornerPower qLo qHi (2955991/33554432:ℚ) (212711225935,212711225944) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (33364695/33554432:ℚ) (9910525000167,9910525000171) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (30598441/33554432:ℚ) (8640150622957,8640150622968) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (6101719/33554432:ℚ) (670897115736,670897115751) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw207,pw235,![pw236,pw237,pw238,pw239]⟩

private def pw240 := cornerPower qLo qHi (2489947/33554432:ℚ) (162065320610,162065320618) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (32898651/33554432:ℚ) (9692013629649,9692013629654) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (30015909/33554432:ℚ) (8380894317792,8380894317805) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (6684251/33554432:ℚ) (775213461748,775213461764) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw7,pw235,![pw240,pw241,pw242,pw243]⟩

private def pw244 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (HlawkaLower.criticalCornerPowers.2.1.2.1)

private def gap32Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-3/32:ℚ) pw244.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-3/32:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw244 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000101010110 : Fin 3 → ℚ := ![(80939/524288:ℚ), (4204487/16777216:ℚ), (-36715/131072:ℚ)]

private def mixed_000101010110 : ℚ := (7565/16384:ℚ)

private def form_000101010110 : CornerBilinear := cornerBilinearOf 1 shift_000101010110 mixed_000101010110

private theorem check_000101010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101010110) (cross:=mixed_000101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101010110) (ps:=profiles) box_000101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt46 pt45 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw230,pw20,pw37,pw178] (by decide +kernel) (gx:=gap30Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_000101010111 : RayRectangle := box_00010101011.half true true

private theorem check_000101010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101010111 :=
  adaptiveCornerCheck_omitted (r:=box_000101010111) (main:=1) ![⟨(8322777298077,8322777298090),
    (9440428223900,9440428223913),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(175838397709,175838397717),
    (2504042796019,2504042796085),
    (1975308641971,1975308642033)⟩,⟨(704262036380,704262036395),
    (4110497302741,4110497302810),
    (3376097236044,3376097236114)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00010101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010101011 :=
  adaptiveCornerCheck_split box_00010101011 true check_000101010110 check_000101010111

private theorem check_0001010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010101 :=
  adaptiveCornerCheck_split box_0001010101 false check_00010101010 check_00010101011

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

private def pw245 := cornerPower qLo qHi (760079/16777216:ℚ) (74136222200,74136222206) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (15440143/16777216:ℚ) (8766629588553,8766629588563) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (13919985/16777216:ℚ) (7438569954035,7438569954052) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (4954383/16777216:ℚ) (1446762717660,1446762717682) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw245,pw246,pw247,pw248]⟩

private def shift_00010110 : Fin 3 → ℚ := ![(167563/1048576:ℚ), (2083563/8388608:ℚ), (-458277/1048576:ℚ)]

private def mixed_00010110 : ℚ := (90731/262144:ℚ)

private def form_00010110 : CornerBilinear := cornerBilinearOf 1 shift_00010110 mixed_00010110

private theorem check_00010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010110) (cross:=mixed_00010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010110) (ps:=profiles) box_00010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt45 pt36 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw201,pw20,pw37,pw138] (by decide +kernel) (gx:=gap7Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_00010111 : RayRectangle := box_0001011.half true true

private def box_000101110 : RayRectangle := box_00010111.half true false

private def pw249 := cornerPower qLo qHi (1628741/33554432:ℚ) (82702979868,82702979873) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (33086021/33554432:ℚ) (9779648560334,9779648560338) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (29828539/33554432:ℚ) (8298126105022,8298126105035) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (5823045/33554432:ℚ) (622985481489,622985481504) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw249,pw250,pw251,pw252]⟩

private def pw253 := cornerPower qLo qHi (631/2097152:ℚ) (26205664,26205667) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (1966711/2097152:ℚ) (9032259507641,9032259507650) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (1703305/2097152:ℚ) (7191483190148,7191483190167) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (524919/2097152:ℚ) (1113231369293,1113231369312) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw253,pw254,pw255,pw256]⟩

private def pw257 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.1)

private def gap33Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw257.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw257 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000101110 : Fin 3 → ℚ := ![(712619/2097152:ℚ), (1742513/4194304:ℚ), (471593/524288:ℚ)]

private def mixed_000101110 : ℚ := (1829/1024:ℚ)

private def form_000101110 : CornerBilinear := cornerBilinearOf 1 shift_000101110 mixed_000101110

private theorem check_000101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101110) (cross:=mixed_000101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101110) (ps:=profiles) box_000101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt49 pt48 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw230,pw20,pw64,pw148] (by decide +kernel) (gx:=gap7Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_000101111 : RayRectangle := box_00010111.half true true

private def box_0001011110 : RayRectangle := box_000101111.half false false

private def box_00010111100 : RayRectangle := box_0001011110.half true false

private theorem check_00010111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111100 :=
  adaptiveCornerCheck_omitted (r:=box_00010111100) (main:=1) ![⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1975308641971,1975308642033),
    (1316872427980,1316872428031)⟩,⟨(799522910413,799522910430),
    (4444444444440,4444444444509),
    (3376097236044,3376097236114)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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

private def pw258 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw259 := cornerPower qLo qHi (46969/2097152:ℚ) (24271655191,24271655195) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (2013049/2097152:ℚ) (9371873106992,9371873106999) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (1788039/2097152:ℚ) (7766703322393,7766703322409) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (440185/2097152:ℚ) (842177962175,842177962192) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw258,pw15,![pw259,pw260,pw261,pw262]⟩

private def pw263 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw264 := cornerPower qLo qHi (286813/16777216:ℚ) (15819012878,15819012882) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (16490403/16777216:ℚ) (9730402549808,9730402549812) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (13918301/16777216:ℚ) (7437143701611,7437143701628) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (2858915/16777216:ℚ) (605238790154,605238790168) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw258,pw263,![pw264,pw265,pw266,pw267]⟩

private def pw268 := cornerPower qLo qHi (725669/16777216:ℚ) (68887551373,68887551378) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (16051547/16777216:ℚ) (9323177727264,9323177727271) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (13308581/16777216:ℚ) (6927420718273,6927420718294) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (3468635/16777216:ℚ) (822235114070,822235114087) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw3,pw263,![pw268,pw269,pw270,pw271]⟩

private def gap34Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw18.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap35Cap : ℚ := 4*(pw36.cert.values.hi)

private theorem gap35 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_uniform pw36 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0001011111 : Fin 3 → ℚ := ![(10679/65536:ℚ), (2396667/8388608:ℚ), (-1024253/524288:ℚ)]

private def mixed_0001011111 : ℚ := (-8519/4096:ℚ)

private def form_0001011111 : CornerBilinear := cornerBilinearOf 1 shift_0001011111 mixed_0001011111

private theorem check_0001011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001011111) (cross:=mixed_0001011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001011111) (ps:=profiles) box_0001011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt52 pt50 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw257,pw20,pw16,pw164] (by decide +kernel) (gx:=gap34Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private theorem check_000101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101111 :=
  adaptiveCornerCheck_split box_000101111 false check_0001011110 check_0001011111

private theorem check_00010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111 :=
  adaptiveCornerCheck_split box_00010111 true check_000101110 check_000101111

private theorem check_0001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011 :=
  adaptiveCornerCheck_split box_0001011 true check_00010110 check_00010111

private theorem check_000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101 :=
  adaptiveCornerCheck_split box_000101 false check_0001010 check_0001011

private theorem check_00010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_split box_00010 true check_000100 check_000101

private def box_00011 : RayRectangle := box_0001.half false true

private def box_000110 : RayRectangle := box_00011.half true false

private def pw272 := cornerPower qLo qHi (81437/2097152:ℚ) (58066011890,58066011895) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (1654301/2097152:ℚ) (6866327137156,6866327137176) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (1491427/2097152:ℚ) (5826145374035,5826145374059) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (1130013/2097152:ℚ) (3752873421974,3752873422001) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw40,pw63,![pw272,pw273,pw274,pw275]⟩

private def shift_000110 : Fin 3 → ℚ := ![(1123563/4194304:ℚ), (2567923/8388608:ℚ), (-599771/2097152:ℚ)]

private def mixed_000110 : ℚ := (704517/1048576:ℚ)

private def form_000110 : CornerBilinear := cornerBilinearOf 1 shift_000110 mixed_000110

private theorem check_000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000110) (cross:=mixed_000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000110) (ps:=profiles) box_000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt36 pt13 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw138,pw64,pw16,pw18] (by decide +kernel) (gx:=gap6Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_000111 : RayRectangle := box_00011.half true true

private def pw276 := cornerPower qLo qHi (2671743/16777216:ℚ) (543648826214,543648826228) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (14105473/16777216:ℚ) (7596284492907,7596284492924) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (11060351/16777216:ℚ) (5166536144992,5166536145018) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (5716865/16777216:ℚ) (1815230700063,1815230700087) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw40,pw263,![pw276,pw277,pw278,pw279]⟩

private def gap36Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap36 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_000111 : Fin 3 → ℚ := ![(75539/1048576:ℚ), (1824717/8388608:ℚ), (-1342977/2097152:ℚ)]

private def mixed_000111 : ℚ := (-58445/524288:ℚ)

private def form_000111 : CornerBilinear := cornerBilinearOf 1 shift_000111 mixed_000111

private theorem check_000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000111) (cross:=mixed_000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000111) (ps:=profiles) box_000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt53 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw216,pw19,pw16,pw187] (by decide +kernel) (gx:=gap6Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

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

private def pw280 := cornerPower qLo qHi (532623/16777216:ℚ) (42194001856,42194001861) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (17309839/16777216:ℚ) (10507826809679,10507826809685) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (16244593/16777216:ℚ) (9501517957507,9501517957513) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw0,pw263,![pw280,pw281,pw282,pw280]⟩

private def pw283 := cornerPower qLo qHi (152203/16777216:ℚ) (5794771848,5794771852) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (17673589/16777216:ℚ) (10859950556561,10859950556571) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (15880843/16777216:ℚ) (9166518927450,9166518927458) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw283,pw284,pw285,pw283]⟩

private def pw286 := cornerPower qLo qHi (31397/4194304:ℚ) (4272986182,4272986186) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (4225701/4194304:ℚ) (10118903891215,10118903891218) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (3900763/4194304:ℚ) (8913685206784,8913685206793) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (293541/4194304:ℚ) (147700634856,147700634863) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw27,pw263,![pw286,pw287,pw288,pw289]⟩

private def pw290 := cornerPower qLo qHi (1134749/33554432:ℚ) (46639917592,46639917596) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (34516835/33554432:ℚ) (10458395063768,10458395063774) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (30494877/33554432:ℚ) (8593846519193,8593846519205) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (962403/33554432:ℚ) (35922376046,35922376051) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw27,pw15,![pw290,pw291,pw292,pw293]⟩

private def gap37Cap : ℚ := 4*(pw36.cert.values.hi)

private theorem gap37 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_uniform pw36 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000000 : Fin 3 → ℚ := ![(117253/524288:ℚ), (2408671/8388608:ℚ), (-145361/262144:ℚ)]

private def mixed_0010000000 : ℚ := (-16273/65536:ℚ)

private def form_0010000000 : CornerBilinear := cornerBilinearOf 1 shift_0010000000 mixed_0010000000

private theorem check_0010000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000000) (cross:=mixed_0010000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000000) (ps:=profiles) box_0010000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt57 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw257,pw21,pw19,pw244] (by decide +kernel) (gx:=gap2Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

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

private def pw294 := cornerPower qLo qHi (970125/16777216:ℚ) (109140837956,109140837962) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (17904243/16777216:ℚ) (11085444407340,11085444407351) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (15650189/16777216:ℚ) (8956403321276,8956403321286) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw294,pw295,pw296,pw294]⟩

private def pw297 := cornerPower qLo qHi (358707/4194304:ℚ) (202948928413,202948928421) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (4359885/4194304:ℚ) (10632890702239,10632890702247) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (3766579/4194304:ℚ) (8432608267184,8432608267197) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (96563/4194304:ℚ) (25355402430,25355402435) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw27,pw17,![pw297,pw298,pw299,pw300]⟩

private def gap38Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw257.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw257 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000010 : Fin 3 → ℚ := ![(19831/65536:ℚ), (3204087/8388608:ℚ), (-543069/262144:ℚ)]

private def mixed_0010000010 : ℚ := (-99063/65536:ℚ)

private def form_0010000010 : CornerBilinear := cornerBilinearOf 1 shift_0010000010 mixed_0010000010

private theorem check_0010000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000010) (cross:=mixed_0010000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000010) (ps:=profiles) box_0010000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt60 pt59 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw244,pw65,pw19,pw257] (by decide +kernel) (gx:=gap2Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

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

private def box_00100001 : RayRectangle := box_0010000.half true true

private def pw301 := cornerPower qLo qHi (1385929/8388608:ℚ) (576288943642,576288943656) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (9099831/8388608:ℚ) (11376744523278,11376744523291) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (7677385/8388608:ℚ) (8689925693437,8689925693448) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw0,pw63,![pw301,pw302,pw303,pw301]⟩

private def pw304 := cornerPower qLo qHi (3822811/33554432:ℚ) (319741183545,319741183556) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (33925925/33554432:ℚ) (10176044167274,10176044167279) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (28988635/33554432:ℚ) (7930851407459,7930851407474) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (371493/33554432:ℚ) (7945688204,7945688208) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw7,pw17,![pw304,pw305,pw306,pw307]⟩

private def pw308 := cornerPower qLo qHi (7526911/33554432:ℚ) (935725277334,935725277352) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (34416129/33554432:ℚ) (10410073886645,10410073886651) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (28498431/33554432:ℚ) (7719342095120,7719342095137) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (3332607/33554432:ℚ) (257239012837,257239012846) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw7,pw63,![pw308,pw309,pw310,pw311]⟩

private def gap39Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw230.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw230 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100001 : Fin 3 → ℚ := ![(315225/2097152:ℚ), (523127/2097152:ℚ), (-1155693/1048576:ℚ)]

private def mixed_00100001 : ℚ := (-50317/131072:ℚ)

private def form_00100001 : CornerBilinear := cornerBilinearOf 1 shift_00100001 mixed_00100001

private theorem check_00100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100001) (cross:=mixed_00100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100001) (ps:=profiles) box_00100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt62 pt63 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw178,pw65,pw37,pw216] (by decide +kernel) (gx:=gap0Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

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

private def pw312 := cornerPower qLo qHi (3273113/8388608:ℚ) (2249987050319,2249987050344) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (9309799/8388608:ℚ) (11795604269817,11795604269833) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (7467417/8388608:ℚ) (8316268318240,8316268318253) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw0,pw40,![pw312,pw313,pw314,pw312]⟩

private def pw315 := cornerPower qLo qHi (15158355/33554432:ℚ) (2838134021128,2838134021155) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (35173293/33554432:ℚ) (10775397664740,10775397664749) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (27741267/33554432:ℚ) (7396813920810,7396813920828) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (10964051/33554432:ℚ) (1698473392096,1698473392120) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw7,pw40,![pw315,pw316,pw317,pw318]⟩

private def gap40Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw178.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw178 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw319 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.1)

private def shift_0010010 : Fin 3 → ℚ := ![(196665/2097152:ℚ), (894585/4194304:ℚ), (-125503/131072:ℚ)]

private def mixed_0010010 : ℚ := (-20677/131072:ℚ)

private def form_0010010 : CornerBilinear := cornerBilinearOf 1 shift_0010010 mixed_0010010

private theorem check_0010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010010) (cross:=mixed_0010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010010) (ps:=profiles) box_0010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt65 pt64 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw117,pw319,pw37,pw138] (by decide +kernel) (gx:=gap0Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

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

private def pw320 := cornerPower qLo qHi (5005821/33554432:ℚ) (490214081389,490214081402) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (32742915/33554432:ℚ) (9619396041781,9619396041786) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (25977341/33554432:ℚ) (6665353419501,6665353419522) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (3382787/33554432:ℚ) (263405060202,263405060211) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw320,pw321,pw322,pw323]⟩

private def pw324 := cornerPower qLo qHi (3351031/33554432:ℚ) (259496663699,259496663709) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (30203401/33554432:ℚ) (8464019503736,8464019503749) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (24322551/33554432:ℚ) (6005042998569,6005042998592) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (9231881/33554432:ℚ) (1293279525371,1293279525391) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw23,pw263,![pw324,pw325,pw326,pw327]⟩

private def pw328 := cornerPower qLo qHi (1757363/8388608:ℚ) (839619288280,839619288297) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (7679821/8388608:ℚ) (8694296275899,8694296275910) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (5951667/8388608:ℚ) (5804426505760,5804426505784) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (1388365/8388608:ℚ) (577895214326,577895214340) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw23,pw17,![pw328,pw329,pw330,pw331]⟩

private def gap41Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap41 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00101000 : Fin 3 → ℚ := ![(197459/2097152:ℚ), (490965/2097152:ℚ), (-2200959/2097152:ℚ)]

private def mixed_00101000 : ℚ := (-61969/131072:ℚ)

private def form_00101000 : CornerBilinear := cornerBilinearOf 1 shift_00101000 mixed_00101000

private theorem check_00101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00101000) (cross:=mixed_00101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00101000) (ps:=profiles) box_00101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt67 pt68 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw201,pw20,pw55,pw164] (by decide +kernel) (gx:=gap3Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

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

private def pw332 := cornerPower qLo qHi (5402499/16777216:ℚ) (1659586949940,1659586949963) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (15569021/16777216:ℚ) (8882891340191,8882891340201) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (11693955/16777216:ℚ) (5643437130483,5643437130508) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (888957/16777216:ℚ) (95026077599,95026077605) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw23,pw63,![pw332,pw333,pw334,pw335]⟩

private def pw336 := cornerPower qLo qHi (12916753/33554432:ℚ) (2202318040507,2202318040533) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (29026287/33554432:ℚ) (7947184334115,7947184334131) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (21305361/33554432:ℚ) (4867979282040,4867979282067) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (3860463/33554432:ℚ) (324746947738,324746947748) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw40,pw63,![pw336,pw337,pw338,pw339]⟩

private def gap42Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap42 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0010101 : Fin 3 → ℚ := ![(104697/2097152:ℚ), (1731955/8388608:ℚ), (-3856163/4194304:ℚ)]

private def mixed_0010101 : ℚ := (-29825/131072:ℚ)

private def form_0010101 : CornerBilinear := cornerBilinearOf 1 shift_0010101 mixed_0010101

private theorem check_0010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010101) (cross:=mixed_0010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010101) (ps:=profiles) box_0010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt70 pt55 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw138,pw37,pw18,pw137] (by decide +kernel) (gx:=gap4Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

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

private def pw340 := cornerPower qLo qHi (14319163/16777216:ℚ) (7779487602278,7779487602294) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (19235269/16777216:ℚ) (12419739507522,12419739507543) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw340,pw341,pw340,pw340]⟩

private def pw342 := cornerPower qLo qHi (30781665/33554432:ℚ) (8722295916993,8722295917004) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (36327199/33554432:ℚ) (11341035524945,11341035524958) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (26587361/33554432:ℚ) (6915131694540,6915131694560) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw342,pw343,pw344,pw344]⟩

private def gap43Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw48.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw48 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw345 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_001100 : Fin 3 → ℚ := ![(108685/2097152:ℚ), (1661451/8388608:ℚ), (-3888377/4194304:ℚ)]

private def mixed_001100 : ℚ := (-19359/262144:ℚ)

private def form_001100 : CornerBilinear := cornerBilinearOf 1 shift_001100 mixed_001100

private theorem check_001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001100) (cross:=mixed_001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001100) (ps:=profiles) box_001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt72 pt66 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw345,pw64,pw16] (by decide +kernel) (gx:=gap0Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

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

private def pw346 := cornerPower qLo qHi (15504257/33554432:ℚ) (2941465539269,2941465539296) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (18050175/33554432:ℚ) (3742997739807,3742997739835) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (49058689/33554432:ℚ) (18258495884882,18258495884959) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw263,pw0,![pw346,pw346,pw347,pw348]⟩

private def pw349 := cornerPower qLo qHi (14089357/33554432:ℚ) (2527511054955,2527511054982) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (19465075/33554432:ℚ) (4218578930001,4218578930028) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw263,pw263,![pw349,pw350,pw349,pw350]⟩

private def gap44Cap : ℚ := 4*(pw63.cert.values.hi)

private theorem gap44 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_uniform pw63 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap45Cap : ℚ := 4*(pw40.cert.values.hi)

private theorem gap45 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_uniform pw40 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw351 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_010 : Fin 3 → ℚ := ![(-357263/8388608:ℚ), (2687859/16777216:ℚ), (-6408199/8388608:ℚ)]

private def mixed_010 : ℚ := (-376205/4194304:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 1 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt55 pt74 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw54,pw72,pw55,pw351] (by decide +kernel) (gx:=gap44Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw352 := cornerPower qLo qHi (2583443/4194304:ℚ) (4639029927961,4639029927988) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (3708013/4194304:ℚ) (8225739207207,8225739207221) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (486291/4194304:ℚ) (328737818853,328737818864) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw40,pw40,![pw352,pw353,pw352,pw354]⟩

private def pw355 := cornerPower qLo qHi (4742891/16777216:ℚ) (1350106173191,1350106173212) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (12034325/16777216:ℚ) (5905991633905,5905991633929) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (8937195/16777216:ℚ) (3685387660460,3685387660488) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (7840021/16777216:ℚ) (2994498900568,2994498900595) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw63,pw263,![pw355,pw356,pw357,pw358]⟩

private def pw359 := cornerPower qLo qHi (25030207/33554432:ℚ) (6284306150918,6284306150940) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (25301441/33554432:ℚ) (6392581163411,6392581163434) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (16641599/33554432:ℚ) (3290728111987,3290728112015) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (135617/33554432:ℚ) (1608770427,1608770431) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw63,pw40,![pw359,pw360,pw361,pw362]⟩

private def gap46Cap : ℚ := 4*(pw63.cert.values.hi)

private theorem gap46 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_uniform pw63 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw363 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def shift_01100 : Fin 3 → ℚ := ![(6501/524288:ℚ), (1574569/8388608:ℚ), (-922023/1048576:ℚ)]

private def mixed_01100 : ℚ := (-220367/2097152:ℚ)

private def form_01100 : CornerBilinear := cornerBilinearOf 1 shift_01100 mixed_01100

private theorem check_01100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100) (cross:=mixed_01100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100) (ps:=profiles) box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt76 pt77 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw64,pw363,pw117] (by decide +kernel) (gx:=gap24Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel) hx hy)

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

private def pw364 := cornerPower qLo qHi (20415899/16777216:ℚ) (13649472070492,13649472070524) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (13138533/16777216:ℚ) (6787654766825,6787654766845) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (7832987/16777216:ℚ) (2990241796230,2990241796257) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw63,pw0,![pw364,pw365,pw366,pw366]⟩

private def pw367 := cornerPower qLo qHi (45425161/33554432:ℚ) (16162048369502,16162048369558) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (21683703/33554432:ℚ) (5005702682449,5005702682476) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (11870729/33554432:ℚ) (1926415695938,1926415695962) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw263,pw0,![pw367,pw368,pw369,pw369]⟩

private def gap47Cap : ℚ := 4*(pw40.cert.values.hi)

private theorem gap47 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_uniform pw40 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw370 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw371 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0111 : Fin 3 → ℚ := ![(-409271/4194304:ℚ), (2687859/16777216:ℚ), (-3639647/4194304:ℚ)]

private def mixed_0111 : ℚ := (2553/1048576:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 1 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt77 pt79 pt75 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw370,pw55,pw187,pw371] (by decide +kernel) (gx:=gap36Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel) hx hy)

private theorem check_011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw372 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw373 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt81 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw372,pw372,pw372,pw373]⟩

private def pw374 := cornerPower qLo qHi (66308239/33554432:ℚ) (29434713100976,29434713101193) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (800625/33554432:ℚ) (26833817131,26833817135) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw374,pw375,pw375,pw375]⟩

private def gap48Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap48 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw376 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(-714727/8388608:ℚ), (454191/4194304:ℚ), (-13687493/16777216:ℚ)]

private def mixed_1 : ℚ := (-334551/2097152:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 1 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt74 pt80 pt81 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw376,pw49,pw187,pw376] (by decide +kernel) (gx:=gap47Cap) (gy:=gap48Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 1 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(139/1980:ℚ), (1181/2640:ℚ), (3821/7920:ℚ), (0:ℚ)], ![(139/2000:ℚ), (3543/8000:ℚ), (3821/8000:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (329/720:ℚ), (3821/7920:ℚ), (0:ℚ)], ![(3/50:ℚ), (3619/8000:ℚ), (3821/8000:ℚ), (1/100:ℚ)], ![(259/3960:ℚ), (1181/2640:ℚ), (3859/7920:ℚ), (0:ℚ)], ![(259/4000:ℚ), (3543/8000:ℚ), (3859/8000:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (3581/7920:ℚ), (3859/7920:ℚ), (0:ℚ)], ![(3/50:ℚ), (3581/8000:ℚ), (3859/8000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(3821/7920:ℚ), (1181/2640:ℚ), (139/1980:ℚ)], ![(3980134131/8388608000:ℚ), (3742997933/8388608000:ℚ), (20796123/262144000:ℚ)], ![(3821/7920:ℚ), (329/720:ℚ), (2/33:ℚ)], ![(3980245521/8388608000:ℚ), (3822521829/8388608000:ℚ), (11716813/167772160:ℚ)], ![(3859/7920:ℚ), (1181/2640:ℚ), (259/3960:ℚ)], ![(1002064191/2097152000:ℚ), (3754690473/8388608000:ℚ), (625660763/8388608000:ℚ)], ![(3859/7920:ℚ), (3581/7920:ℚ), (2/33:ℚ)], ![(4020089069/8388608000:ℚ), (1891339023/4194304000:ℚ), (117168177/1677721600:ℚ)]]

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


end HlawkaExplicitHighZeroBox10101110Ray1
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox11100Ray1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(69/440:ℚ), (173/440:ℚ), (9/20:ℚ), (0:ℚ)],![(9/20:ℚ), (173/440:ℚ), (69/440:ℚ)]⟩,
  ⟨![(621/4000:ℚ), (1557/4000:ℚ), (891/2000:ℚ), (1/100:ℚ)],![(2570128394551/5808000000000:ℚ), (50211045713647/127776000000000:ℚ), (21022129606231/127776000000000:ℚ)]⟩,
  ⟨![(223/1584:ℚ), (3241/7920:ℚ), (9/20:ℚ), (0:ℚ)],![(9/20:ℚ), (3241/7920:ℚ), (223/1584:ℚ)]⟩,
  ⟨![(223/1600:ℚ), (3241/8000:ℚ), (891/2000:ℚ), (1/100:ℚ)],![(92687343880297/209088000000000:ℚ), (3753241301741497/9199872000000000:ℚ), (91225837835029/613324800000000:ℚ)]⟩,
  ⟨![(223/1584:ℚ), (173/440:ℚ), (3691/7920:ℚ), (0:ℚ)],![(3691/7920:ℚ), (173/440:ℚ), (223/1584:ℚ)]⟩,
  ⟨![(223/1600:ℚ), (1557/4000:ℚ), (3691/8000:ℚ), (1/100:ℚ)],![(4204919725757197/9199872000000000:ℚ), (1812229937966059/4599936000000000:ℚ), (91366159887379/613324800000000:ℚ)]⟩,
  ⟨![(247/1980:ℚ), (3241/7920:ℚ), (3691/7920:ℚ), (0:ℚ)],![(3691/7920:ℚ), (3241/7920:ℚ), (247/1980:ℚ)]⟩,
  ⟨![(247/2000:ℚ), (3241/8000:ℚ), (3691/8000:ℚ), (1/100:ℚ)],![(468045949639619/1022208000000000:ℚ), (418093328169569/1022208000000000:ℚ), (34017180547703/255552000000000:ℚ)]⟩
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

private def pw1 := cornerPower qLo qHi (29669385/33554432:ℚ) (8228060347938,8228060347952) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (37439479/33554432:ℚ) (11896312531587,11896312531604) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw4 := cornerPower qLo qHi (7814543/16777216:ℚ) (2979089771839,2979089771866) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (16203151/16777216:ℚ) (9463127828682,9463127828689) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (17351281/16777216:ℚ) (10547727781927,10547727781934) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw8 := cornerPower qLo qHi (3245089/4194304:ℚ) (6658592087135,6658592087156) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (4094943/4194304:ℚ) (9627140304736,9627140304741) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (4293665/4194304:ℚ) (10378062901564,10378062901569) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (1496539/4194304:ℚ) (1952609404848,1952609404873) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (3593691/4194304:ℚ) (7827419832616,7827419832632) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (3746341/4194304:ℚ) (8360908477466,8360908477479) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (2545115/4194304:ℚ) (4530419651600,4530419651627) (by decide +kernel)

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

private def pw19 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw20 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def pw21 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.1)

private def pw22 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.1)

private def shift_00000 : Fin 3 → ℚ := ![(589429/4194304:ℚ), (3946503/16777216:ℚ), (-5444095/8388608:ℚ)]

private def mixed_00000 : ℚ := (51899/2097152:ℚ)

private def form_00000 : CornerBilinear := cornerBilinearOf 1 shift_00000 mixed_00000

private theorem check_00000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000) (cross:=mixed_00000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000) (ps:=profiles) box_00000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw20,pw21,pw22] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_00001 : RayRectangle := box_0000.half false true

private def pw23 := cornerPower qLo qHi (21699607/33554432:ℚ) (5011523045906,5011523045932) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (28632041/33554432:ℚ) (7776781776938,7776781776954) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (38476823/33554432:ℚ) (12422955605358,12422955605379) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw23,pw23,pw24,pw25]⟩

private def pw26 := cornerPower qLo qHi (496545/2097152:ℚ) (1019376126425,1019376126444) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (1545121/2097152:ℚ) (6162077045136,6162077045159) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (1600607/2097152:ℚ) (6516467941128,6516467941150) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw26,pw27,pw28,pw27]⟩

private def gap2Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw18.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw29 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def pw30 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw31 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def pw32 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_00001 : Fin 3 → ℚ := ![(400225/4194304:ℚ), (3378891/16777216:ℚ), (-4899253/8388608:ℚ)]

private def mixed_00001 : ℚ := (233513/2097152:ℚ)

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

private def box_00010000 : RayRectangle := box_0001000.half true false

private def pw33 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw34 := cornerPower qLo qHi (6118461/16777216:ℚ) (2021451255539,2021451255563) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (16604221/16777216:ℚ) (9837063263374,9837063263378) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (16950211/16777216:ℚ) (10163922508871,10163922508875) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw33,![pw34,pw35,pw36,pw34]⟩

private def pw37 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw38 := cornerPower qLo qHi (1724795/4194304:ℚ) (2445273469955,2445273469981) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (3821947/4194304:ℚ) (8629919642107,8629919642119) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (4042373/4194304:ℚ) (9431989779133,9431989779139) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (2249083/4194304:ℚ) (3724113349242,3724113349270) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw37,pw3,![pw38,pw39,pw40,pw41]⟩

private def pw42 := cornerPower qLo qHi (10426893/33554432:ℚ) (1568487274413,1568487274436) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (31398413/33554432:ℚ) (9000905543239,9000905543249) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (31516147/33554432:ℚ) (9054457480414,9054457480423) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (14621197/33554432:ℚ) (2680389402775,2680389402802) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw37,pw33,![pw42,pw43,pw44,pw45]⟩

private def pw46 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw30.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw47 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw47.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw47 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw48 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def pw49 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def pw50 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def shift_00010000 : Fin 3 → ℚ := ![(174607/1048576:ℚ), (2427071/8388608:ℚ), (-282359/524288:ℚ)]

private def mixed_00010000 : ℚ := (20697/262144:ℚ)

private def form_00010000 : CornerBilinear := cornerBilinearOf 1 shift_00010000 mixed_00010000

private theorem check_00010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010000) (cross:=mixed_00010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010000) (ps:=profiles) box_00010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt6 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw48,pw31,pw49,pw50] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_00010001 : RayRectangle := box_0001000.half true true

private def box_000100010 : RayRectangle := box_00010001.half false false

private def box_0001000100 : RayRectangle := box_000100010.half true false

private theorem check_0001000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000100 :=
  adaptiveCornerCheck_omitted (r:=box_0001000100) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1840611287094,1840611287117),
    (5634096291049,5634096291111),
    (5064145854069,5064145854135)⟩,⟨(2112786109142,2112786109167),
    (6165745954114,6165745954171),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001000101 : RayRectangle := box_000100010.half true true

private theorem check_0001000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000101 :=
  adaptiveCornerCheck_omitted (r:=box_0001000101) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1339159542896,1339159542917),
    (5064145854069,5064145854135),
    (4444444444440,4444444444509)⟩,⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100010 :=
  adaptiveCornerCheck_split box_000100010 true check_0001000100 check_0001000101

private def box_000100011 : RayRectangle := box_00010001.half false true

private def pw51 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw52 := cornerPower qLo qHi (708177/2097152:ℚ) (1789406686756,1789406686779) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (2018897/2097152:ℚ) (9415061506676,9415061506683) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (2044335/2097152:ℚ) (9603776205118,9603776205124) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (839249/2097152:ℚ) (2342062490557,2342062490583) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw51,pw33,![pw52,pw53,pw54,pw55]⟩

private def pw56 := cornerPower qLo qHi (8032305/33554432:ℚ) (1037245139018,1037245139037) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (33198129/33554432:ℚ) (9832221745696,9832221745700) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (31813583/33554432:ℚ) (9190269254219,9190269254227) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (10129457/33554432:ℚ) (1498166215953,1498166215975) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw51,pw17,![pw56,pw57,pw58,pw59]⟩

private def pw60 := cornerPower qLo qHi (7147523/33554432:ℚ) (862081193912,862081193929) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (32313347/33554432:ℚ) (9420141305030,9420141305037) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (30601213/33554432:ℚ) (8641391262840,8641391262852) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (11341827/33554432:ℚ) (1792159550429,1792159550453) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw37,pw17,![pw60,pw61,pw62,pw63]⟩

private def pw64 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw30.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw65 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap6Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw65.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw65 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw66 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw67 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def shift_000100011 : Fin 3 → ℚ := ![(50527/262144:ℚ), (5515447/16777216:ℚ), (-228505/524288:ℚ)]

private def mixed_000100011 : ℚ := (19157/131072:ℚ)

private def form_000100011 : CornerBilinear := cornerBilinearOf 1 shift_000100011 mixed_000100011

private theorem check_000100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100011) (cross:=mixed_000100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100011) (ps:=profiles) box_000100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt10 pt8 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw66,pw31,pw31,pw67] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_00010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001 :=
  adaptiveCornerCheck_split box_00010001 false check_000100010 check_000100011

private theorem check_0001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000 :=
  adaptiveCornerCheck_split box_0001000 true check_00010000 check_00010001

private def box_0001001 : RayRectangle := box_000100.half false true

private def pw68 := cornerPower qLo qHi (2697999/16777216:ℚ) (552140946653,552140946666) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (15280911/16777216:ℚ) (8623767548013,8623767548025) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (14079217/16777216:ℚ) (7573885703009,7573885703026) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (6892303/16777216:ℚ) (2441411389423,2441411389449) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw7,pw17,![pw68,pw69,pw70,pw71]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw16.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap8Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw65.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw65 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw72 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def shift_0001001 : Fin 3 → ℚ := ![(210075/1048576:ℚ), (691861/2097152:ℚ), (-241859/524288:ℚ)]

private def mixed_0001001 : ℚ := (74523/524288:ℚ)

private def form_0001001 : CornerBilinear := cornerBilinearOf 1 shift_0001001 mixed_0001001

private theorem check_0001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001001) (cross:=mixed_0001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001001) (ps:=profiles) box_0001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt11 pt3 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw20,pw20,pw72] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100 :=
  adaptiveCornerCheck_split box_000100 false check_0001000 check_0001001

private def box_000101 : RayRectangle := box_00010.half true true

private def box_0001010 : RayRectangle := box_000101.half true false

private def box_00010100 : RayRectangle := box_0001010.half false false

private def box_000101000 : RayRectangle := box_00010100.half false false

private theorem check_000101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101000 :=
  adaptiveCornerCheck_omitted (r:=box_000101000) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(899171284973,899171284991),
    (5064145854069,5064145854135),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000101001 : RayRectangle := box_00010100.half false true

private def box_0001010010 : RayRectangle := box_000101001.half true false

private def box_00010100100 : RayRectangle := box_0001010010.half false false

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

private def box_00010100101 : RayRectangle := box_0001010010.half false true

private def pw73 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (7589285/33554432:ℚ) (948045095792,948045095810) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (32755109/33554432:ℚ) (9625074663608,9625074663614) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (31208027/33554432:ℚ) (8914555817170,8914555817180) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (10735013/33554432:ℚ) (1642582013299,1642582013322) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw73,pw17,![pw74,pw75,pw76,pw77]⟩

private def pw78 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw79 := cornerPower qLo qHi (5990495/33554432:ℚ) (651617707216,651617707231) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (33253471/33554432:ℚ) (9858212779117,9858212779121) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (30709665/33554432:ℚ) (8689981755913,8689981755924) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (9136223/33554432:ℚ) (1272104574077,1272104574098) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw73,pw78,![pw79,pw80,pw81,pw82]⟩

private def pw83 := cornerPower qLo qHi (5556679/33554432:ℚ) (578426219843,578426219857) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (32819655/33554432:ℚ) (9655153674421,9655153674426) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (30094905/33554432:ℚ) (8415880536481,8415880536493) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (9750983/33554432:ℚ) (1410419359869,1410419359891) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw37,pw78,![pw83,pw84,pw85,pw86]⟩

private def pw87 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.1)

private def gap9Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw30.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw88 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def gap10Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-3/16:ℚ) pw88.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw88 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw89 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def shift_00010100101 : Fin 3 → ℚ := ![(57155/262144:ℚ), (6081979/16777216:ℚ), (-79945/262144:ℚ)]

private def mixed_00010100101 : ℚ := (3973/16384:ℚ)

private def form_00010100101 : CornerBilinear := cornerBilinearOf 1 shift_00010100101 mixed_00010100101

private theorem check_00010100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010100101) (cross:=mixed_00010100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010100101) (ps:=profiles) box_00010100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt14 pt11 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw65,pw31,pw89,pw66] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_0001010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010010 :=
  adaptiveCornerCheck_split box_0001010010 false check_00010100100 check_00010100101

private def box_0001010011 : RayRectangle := box_000101001.half true true

private theorem check_0001010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010011 :=
  adaptiveCornerCheck_omitted (r:=box_0001010011) (main:=1) ![⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩,⟨(1111111111109,1111111111128),
    (5064145854069,5064145854135),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101001 :=
  adaptiveCornerCheck_split box_000101001 true check_0001010010 check_0001010011

private theorem check_00010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100 :=
  adaptiveCornerCheck_split box_00010100 false check_000101000 check_000101001

private def box_00010101 : RayRectangle := box_0001010.half false true

private def box_000101010 : RayRectangle := box_00010101.half false false

private def box_0001010100 : RayRectangle := box_000101010.half true false

private def pw90 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw91 := cornerPower qLo qHi (1567079/8388608:ℚ) (700160960736,700160960752) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (7858535/8388608:ℚ) (9017143767523,9017143767532) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (7345817/8388608:ℚ) (8102652921450,8102652921464) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (3139943/8388608:ℚ) (2106631180790,2106631180815) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw90,pw17,![pw91,pw92,pw93,pw94]⟩

private def pw95 := cornerPower qLo qHi (4695797/33554432:ℚ) (442973463538,442973463550) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (31958773/33554432:ℚ) (9256834923156,9256834923164) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (28858635/33554432:ℚ) (7874554566464,7874554566480) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (10987253/33554432:ℚ) (1704173732062,1704173732085) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw90,pw78,![pw95,pw96,pw97,pw98]⟩

private def pw99 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def gap11Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw99.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw99 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw100 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0001010100 : Fin 3 → ℚ := ![(242669/1048576:ℚ), (6278665/16777216:ℚ), (-142859/524288:ℚ)]

private def mixed_0001010100 : ℚ := (18325/65536:ℚ)

private def form_0001010100 : CornerBilinear := cornerBilinearOf 1 shift_0001010100 mixed_0001010100

private theorem check_0001010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001010100) (cross:=mixed_0001010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001010100) (ps:=profiles) box_0001010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt15 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw31,pw89,pw47] (by decide +kernel) (gx:=gap11Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_0001010101 : RayRectangle := box_000101010.half true true

private def pw101 := cornerPower qLo qHi (1003093/8388608:ℚ) (345232677939,345232677950) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (8343125/8388608:ℚ) (9914199778218,9914199778221) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (7385515/8388608:ℚ) (8172164979984,8172164979998) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (2051669/8388608:ℚ) (1073160074309,1073160074328) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw37,pw15,![pw101,pw102,pw103,pw104]⟩

private def pw105 := cornerPower qLo qHi (49677/524288:ℚ) (238740613116,238740613125) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (508429/524288:ℚ) (9524829901656,9524829901663) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (441843/524288:ℚ) (7624901074566,7624901074583) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (147981/524288:ℚ) (1346724386603,1346724386624) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw90,pw15,![pw105,pw106,pw107,pw108]⟩

private def pw109 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap12Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-1/8:ℚ) pw109.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw109 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001010101 : Fin 3 → ℚ := ![(33901/131072:ℚ), (3408911/8388608:ℚ), (-105999/1048576:ℚ)]

private def mixed_0001010101 : ℚ := (13919/32768:ℚ)

private def form_0001010101 : CornerBilinear := cornerBilinearOf 1 shift_0001010101 mixed_0001010101

private theorem check_0001010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001010101) (cross:=mixed_0001010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001010101) (ps:=profiles) box_0001010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt18 pt17 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw31,pw19,pw66] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_000101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101010 :=
  adaptiveCornerCheck_split box_000101010 true check_0001010100 check_0001010101

private def box_000101011 : RayRectangle := box_00010101.half false true

private def pw110 := cornerPower qLo qHi (591507/8388608:ℚ) (149468997059,149468997066) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (7931539/8388608:ℚ) (9150271936000,9150271936009) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (6748525/8388608:ℚ) (7083552154240,7083552154259) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (2688659/8388608:ℚ) (1647343482218,1647343482241) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw110,pw111,pw112,pw113]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw16.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap14Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw109.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw109 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000101011 : Fin 3 → ℚ := ![(147147/524288:ℚ), (3530945/8388608:ℚ), (-112301/1048576:ℚ)]

private def mixed_000101011 : ℚ := (29509/65536:ℚ)

private def form_000101011 : CornerBilinear := cornerBilinearOf 1 shift_000101011 mixed_000101011

private theorem check_000101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101011) (cross:=mixed_000101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101011) (ps:=profiles) box_000101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt19 pt12 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw31,pw19,pw67] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_00010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010101 :=
  adaptiveCornerCheck_split box_00010101 false check_000101010 check_000101011

private theorem check_0001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010 :=
  adaptiveCornerCheck_split box_0001010 false check_00010100 check_00010101

private def box_0001011 : RayRectangle := box_000101.half true true

private def box_00010110 : RayRectangle := box_0001011.half true false

private def box_000101100 : RayRectangle := box_00010110.half false false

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

private def box_000101101 : RayRectangle := box_00010110.half false true

private def box_0001011010 : RayRectangle := box_000101101.half false false

private def box_00010110100 : RayRectangle := box_0001011010.half false false

private theorem check_00010110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110100 :=
  adaptiveCornerCheck_omitted (r:=box_00010110100) (main:=1) ![⟨(7864698390614,7864698390629),
    (9248618931175,9248618931191),
    (9053944576526,9053944576545)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩,⟨(1003074095170,1003074095188),
    (4761456152524,4761456152591),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010110101 : RayRectangle := box_0001011010.half false true

private def box_000101101010 : RayRectangle := box_00010110101.half true false

private theorem check_000101101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101101010 :=
  adaptiveCornerCheck_omitted (r:=box_000101101010) (main:=1) ![⟨(7416262031325,7416262031343),
    (9053944576526,9053944576545),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(299723761657,299723761667),
    (2962962962958,2962962963027),
    (2504042796019,2504042796085)⟩,⟨(1339159542896,1339159542917),
    (5064145854069,5064145854135),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000101101011 : RayRectangle := box_00010110101.half true true

private theorem check_000101101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101101011 :=
  adaptiveCornerCheck_omitted (r:=box_000101101011) (main:=1) ![⟨(7416262031325,7416262031343),
    (9053944576526,9053944576545),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(175838397709,175838397717),
    (2504042796019,2504042796085),
    (1975308641971,1975308642033)⟩,⟨(1111111111109,1111111111128),
    (4761456152524,4761456152591),
    (4110497302741,4110497302810)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00010110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110101 :=
  adaptiveCornerCheck_split box_00010110101 true check_000101101010 check_000101101011

private theorem check_0001011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011010 :=
  adaptiveCornerCheck_split box_0001011010 false check_00010110100 check_00010110101

private def box_0001011011 : RayRectangle := box_000101101.half false true

private def pw114 := cornerPower qLo qHi (1749425/33554432:ℚ) (92624019482,92624019488) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (33206705/33554432:ℚ) (9836247753677,9836247753681) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (27610703/33554432:ℚ) (7341712575206,7341712575224) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (8040881/33554432:ℚ) (1039000961320,1039000961339) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw90,pw46,![pw114,pw115,pw116,pw117]⟩

private def pw118 := cornerPower qLo qHi (251575/8388608:ℚ) (38553745683,38553745688) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (8115895/8388608:ℚ) (9489651672873,9489651672879) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (6564169/8388608:ℚ) (6779308726018,6779308726039) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (2348727/8388608:ℚ) (1329663710875,1329663710896) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw7,pw46,![pw118,pw119,pw120,pw121]⟩

private def pw122 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.1)

private def gap15Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw122.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw122 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw123 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0001011011 : Fin 3 → ℚ := ![(187813/524288:ℚ), (2087097/4194304:ℚ), (132737/262144:ℚ)]

private def mixed_0001011011 : ℚ := (70175/65536:ℚ)

private def form_0001011011 : CornerBilinear := cornerBilinearOf 1 shift_0001011011 mixed_0001011011

private theorem check_0001011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001011011) (cross:=mixed_0001011011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001011011) (ps:=profiles) box_0001011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt21 pt20 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw31,pw123,pw66] (by decide +kernel) (gx:=gap13Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_000101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101101 :=
  adaptiveCornerCheck_split box_000101101 false check_0001011010 check_0001011011

private theorem check_00010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110 :=
  adaptiveCornerCheck_split box_00010110 false check_000101100 check_000101101

private def box_00010111 : RayRectangle := box_0001011.half true true

private def box_000101110 : RayRectangle := box_00010111.half false false

private def box_0001011100 : RayRectangle := box_000101110.half true false

private theorem check_0001011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011100 :=
  adaptiveCornerCheck_omitted (r:=box_0001011100) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1975308641971,1975308642033),
    (1316872427980,1316872428031)⟩,⟨(299723761657,299723761667),
    (3756064194031,3756064194101),
    (1316872427980,1316872428031)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001011101 : RayRectangle := box_000101110.half true true

private theorem check_0001011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011101 :=
  adaptiveCornerCheck_omitted (r:=box_0001011101) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (0,0)⟩,⟨(175838397709,175838397717),
    (3376097236044,3376097236114),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101110 :=
  adaptiveCornerCheck_split box_000101110 true check_0001011100 check_0001011101

private def box_000101111 : RayRectangle := box_00010111.half false true

private def box_0001011110 : RayRectangle := box_000101111.half true false

private def box_00010111100 : RayRectangle := box_0001011110.half false false

private theorem check_00010111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111100 :=
  adaptiveCornerCheck_omitted (r:=box_00010111100) (main:=1) ![⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1975308641971,1975308642033),
    (1316872427980,1316872428031)⟩,⟨(799522910413,799522910430),
    (4444444444440,4444444444509),
    (3376097236044,3376097236114)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010111101 : RayRectangle := box_0001011110.half false true

private def box_000101111010 : RayRectangle := box_00010111101.half false false

private theorem check_000101111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101111010 :=
  adaptiveCornerCheck_omitted (r:=box_000101111010) (main:=1) ![⟨(6977617654195,6977617654214),
    (8856253776909,8856253776931),
    (8655380965571,8655380965596)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1975308641971,1975308642033),
    (1316872427980,1316872428031)⟩,⟨(1111111111109,1111111111128),
    (4761456152524,4761456152591),
    (4110497302741,4110497302810)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000101111011 : RayRectangle := box_00010111101.half false true

private def pw124 := cornerPower qLo qHi (25/32:ℚ) (6762016379352,6762016379372) (HlawkaLower.criticalCornerPowers.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw125 := cornerPower qLo qHi (685525/16777216:ℚ) (62945975227,62945975232) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (16414165/16777216:ℚ) (9659198941747,9659198941753) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (13470251/16777216:ℚ) (7061273063268,7061273063288) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (4355541/16777216:ℚ) (1179567140569,1179567140589) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw124,pw46,![pw125,pw126,pw127,pw128]⟩

private def pw129 := cornerPower qLo qHi (738545/33554432:ℚ) (23611634795,23611634799) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (33244401/33554432:ℚ) (9853951373893,9853951373897) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (26524431/33554432:ℚ) (6889207749560,6889207749581) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (8078577/33554432:ℚ) (1046731704949,1046731704967) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw124,pw64,![pw129,pw130,pw131,pw132]⟩

private def pw133 := cornerPower qLo qHi (415699/33554432:ℚ) (9495604437,9495604441) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (32921555/33554432:ℚ) (9702710449168,9702710449173) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (25798701/33554432:ℚ) (6592851255872,6592851255894) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (8804307/33554432:ℚ) (1199637595244,1199637595264) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw7,pw64,![pw133,pw134,pw135,pw136]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (-25/32:ℚ) (-3/4:ℚ) pw16.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-25/32:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw137 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.1)

private def gap17Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw137.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw137 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw138 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_000101111011 : Fin 3 → ℚ := ![(121673/262144:ℚ), (4929853/8388608:ℚ), (939383/524288:ℚ)]

private def mixed_000101111011 : ℚ := (2619/1024:ℚ)

private def form_000101111011 : CornerBilinear := cornerBilinearOf 1 shift_000101111011 mixed_000101111011

private theorem check_000101111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101111011) (cross:=mixed_000101111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101111011) (ps:=profiles) box_000101111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt24 pt22 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw122,pw31,pw99,pw138] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_00010111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111101 :=
  adaptiveCornerCheck_split box_00010111101 false check_000101111010 check_000101111011

private theorem check_0001011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011110 :=
  adaptiveCornerCheck_split box_0001011110 false check_00010111100 check_00010111101

private def box_0001011111 : RayRectangle := box_000101111.half true true

private theorem check_0001011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011111 :=
  adaptiveCornerCheck_omitted (r:=box_0001011111) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (0,0)⟩,⟨(799522910413,799522910430),
    (4761456152524,4761456152591),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101111 :=
  adaptiveCornerCheck_split box_000101111 true check_0001011110 check_0001011111

private theorem check_00010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111 :=
  adaptiveCornerCheck_split box_00010111 false check_000101110 check_000101111

private theorem check_0001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011 :=
  adaptiveCornerCheck_split box_0001011 true check_00010110 check_00010111

private theorem check_000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101 :=
  adaptiveCornerCheck_split box_000101 true check_0001010 check_0001011

private theorem check_00010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_split box_00010 true check_000100 check_000101

private def box_00011 : RayRectangle := box_0001.half false true

private def box_000110 : RayRectangle := box_00011.half true false

private def pw139 := cornerPower qLo qHi (253503/4194304:ℚ) (117069285912,117069285918) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (3399231/4194304:ℚ) (7166809321839,7166809321858) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (2892225/4194304:ℚ) (5548082938498,5548082938523) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (2350655/4194304:ℚ) (3994182249382,3994182249410) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw139,pw140,pw141,pw142]⟩

private def shift_000110 : Fin 3 → ℚ := ![(371487/1048576:ℚ), (933979/2097152:ℚ), (-100789/1048576:ℚ)]

private def mixed_000110 : ℚ := (329809/524288:ℚ)

private def form_000110 : CornerBilinear := cornerBilinearOf 1 shift_000110 mixed_000110

private theorem check_000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000110) (cross:=mixed_000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000110) (ps:=profiles) box_000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt12 pt5 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw47,pw89,pw19,pw16] (by decide +kernel) (gx:=gap2Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_000111 : RayRectangle := box_00011.half true true

private def box_0001110 : RayRectangle := box_000111.half true false

private def pw143 := cornerPower qLo qHi (11145/2097152:ℚ) (2482697480,2482697483) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (1823863/2097152:ℚ) (8014778525771,8014778525786) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (1321865/2097152:ℚ) (4811778972945,4811778972971) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (1037431/2097152:ℚ) (3277354517758,3277354517786) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw143,pw144,pw145,pw146]⟩

private def shift_0001110 : Fin 3 → ℚ := ![(1236791/2097152:ℚ), (2737777/4194304:ℚ), (384515/524288:ℚ)]

private def mixed_0001110 : ℚ := (411813/262144:ℚ)

private def form_0001110 : CornerBilinear := cornerBilinearOf 1 shift_0001110 mixed_0001110

private theorem check_0001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001110) (cross:=mixed_0001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001110) (ps:=profiles) box_0001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt20 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw20,pw123,pw50] (by decide +kernel) (gx:=gap2Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_0001111 : RayRectangle := box_000111.half true true

private def box_00011110 : RayRectangle := box_0001111.half false false

private def box_000111100 : RayRectangle := box_00011110.half true false

private def pw147 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw148 := cornerPower qLo qHi (844911/33554432:ℚ) (29224141313,29224141317) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (30205039/33554432:ℚ) (8464747049949,8464747049962) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (24320913/33554432:ℚ) (6004402037970,6004402037994) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (13427823/33554432:ℚ) (2342017983282,2342017983308) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw147,pw15,![pw148,pw149,pw150,pw151]⟩

private def pw152 := cornerPower qLo qHi (56791/33554432:ℚ) (404877256,404877259) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (31400489/33554432:ℚ) (9001848807208,9001848807218) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (23125463/33554432:ℚ) (5543395002221,5543395002246) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (12526121/33554432:ℚ) (2097692300319,2097692300344) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw147,pw46,![pw152,pw153,pw154,pw155]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw72.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw72 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw156 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (HlawkaLower.criticalCornerPowers.2.1.2.1)

private def pw157 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_000111100 : Fin 3 → ℚ := ![(1492087/2097152:ℚ), (6396699/8388608:ℚ), (609251/262144:ℚ)]

private def mixed_000111100 : ℚ := (229013/65536:ℚ)

private def form_000111100 : CornerBilinear := cornerBilinearOf 1 shift_000111100 mixed_000111100

private theorem check_000111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000111100) (cross:=mixed_000111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000111100) (ps:=profiles) box_000111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt22 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw156,pw20,pw99,pw157] (by decide +kernel) (gx:=gap18Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_000111101 : RayRectangle := box_00011110.half true true

private def box_0001111010 : RayRectangle := box_000111101.half false false

private def box_00011110100 : RayRectangle := box_0001111010.half true false

private def pw158 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw159 := cornerPower qLo qHi (344131/33554432:ℚ) (7038307325,7038307328) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (31801411/33554432:ℚ) (9184696781107,9184696781115) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (24821693/33554432:ℚ) (6201533584213,6201533584236) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (10829891/33554432:ℚ) (1665651017065,1665651017089) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw158,pw46,![pw159,pw160,pw161,pw162]⟩

private def pw163 := cornerPower qLo qHi (7425/16777216:ℚ) (48305726,48305729) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (16245503/16777216:ℚ) (9502361586813,9502361586819) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (12066049/16777216:ℚ) (5930686838125,5930686838149) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (5235455/16777216:ℚ) (1578994815497,1578994815519) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw158,pw64,![pw163,pw164,pw165,pw166]⟩

private def pw167 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def gap19Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-11/16:ℚ) pw167.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw167 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00011110100 : Fin 3 → ℚ := ![(849647/1048576:ℚ), (7107583/8388608:ℚ), (2713127/524288:ℚ)]

private def mixed_00011110100 : ℚ := (57905/8192:ℚ)

private def form_00011110100 : CornerBilinear := cornerBilinearOf 1 shift_00011110100 mixed_00011110100

private theorem check_00011110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011110100) (cross:=mixed_00011110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011110100) (ps:=profiles) box_00011110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt25 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw31,pw99,pw66] (by decide +kernel) (gx:=gap19Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_00011110101 : RayRectangle := box_0001111010.half true true

private def box_000111101010 : RayRectangle := box_00011110101.half true false

private def pw168 := cornerPower qLo qHi (42129/8388608:ℚ) (2269858822,2269858825) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (8299665/8388608:ℚ) (9832471006276,9832471006280) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (6380399/8388608:ℚ) (6480966673999,6480966674021) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (2139281/8388608:ℚ) (1146695947970,1146695947990) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw7,pw87,![pw168,pw169,pw170,pw171]⟩

private def pw172 := cornerPower qLo qHi (100305/16777216:ℚ) (2992255221,2992255224) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (16414767/16777216:ℚ) (9659760432305,9659760432311) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (11896785/16777216:ℚ) (5799365756945,5799365756969) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (5142575/16777216:ℚ) (1534827342890,1534827342913) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw158,pw87,![pw172,pw173,pw174,pw175]⟩

private def pw176 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.1)

private def pw177 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.1)

private def gap20Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw177.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw177 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw178 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def shift_000111101010 : Fin 3 → ℚ := ![(740873/1048576:ℚ), (13006113/16777216:ℚ), (752037/262144:ℚ)]

private def mixed_000111101010 : ℚ := (61423/16384:ℚ)

private def form_000111101010 : CornerBilinear := cornerBilinearOf 1 shift_000111101010 mixed_000111101010

private theorem check_000111101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000111101010) (cross:=mixed_000111101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000111101010) (ps:=profiles) box_000111101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt32 pt31 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw31,pw29,pw178] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_000111101011 : RayRectangle := box_00011110101.half true true

private def box_0001111010110 : RayRectangle := box_000111101011.half false false

private theorem check_0001111010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001111010110 :=
  adaptiveCornerCheck_omitted (r:=box_0001111010110) (main:=1) ![⟨(6130344405266,6130344405289),
    (8451144436577,8451144436606),
    (8243344026051,8243344026083)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4572473707,4572473710),
    (877914951986,877914952028),
    (0,0)⟩,⟨(1280681587941,1280681587962),
    (4914454854596,4914454854663),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001111010111 : RayRectangle := box_000111101011.half false true

private def pw179 := cornerPower qLo qHi (23/32:ℚ) (5924903518724,5924903518747) (HlawkaLower.criticalCornerPowers.2.2.2.2.2.2.1)

private def pw180 := cornerPower qLo qHi (2237/33554432:ℚ) (2404713,2404716) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (33027907/33554432:ℚ) (9752436887143,9752436887148) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (24643773/33554432:ℚ) (6131226496701,6131226496724) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (9434947/33554432:ℚ) (1338656453966,1338656453987) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw179,pw87,![pw180,pw181,pw182,pw183]⟩

private def pw184 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw185 := cornerPower qLo qHi (166575/33554432:ℚ) (2228560317,2228560320) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (33387857/33554432:ℚ) (9921431683750,9921431683754) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (24283823/33554432:ℚ) (5989895228171,5989895228195) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (9270609/33554432:ℚ) (1301889036573,1301889036594) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw179,pw184,![pw185,pw186,pw187,pw188]⟩

private def pw189 := cornerPower qLo qHi (457221/33554432:ℚ) (11042219081,11042219085) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (33097211/33554432:ℚ) (9784891450281,9784891450285) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (23525893/33554432:ℚ) (5696299302256,5696299302280) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (10028539/33554432:ℚ) (1474578149095,1474578149117) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw158,pw184,![pw189,pw190,pw191,pw192]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (-23/32:ℚ) (-11/16:ℚ) pw167.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((-23/32:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw167 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap22Cap : ℚ := 4*(pw176.cert.values.hi)

private theorem gap22 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_uniform pw176 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0001111010111 : Fin 3 → ℚ := ![(116821/262144:ℚ), (9925783/16777216:ℚ), (-2024473/262144:ℚ)]

private def mixed_0001111010111 : ℚ := (-92273/8192:ℚ)

private def form_0001111010111 : CornerBilinear := cornerBilinearOf 1 shift_0001111010111 mixed_0001111010111

private theorem check_0001111010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001111010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001111010111) (cross:=mixed_0001111010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001111010111) (ps:=profiles) box_0001111010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt35 pt33 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw31,pw16,pw178] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_000111101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111101011 :=
  adaptiveCornerCheck_split box_000111101011 false check_0001111010110 check_0001111010111

private theorem check_00011110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011110101 :=
  adaptiveCornerCheck_split box_00011110101 true check_000111101010 check_000111101011

private theorem check_0001111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001111010 :=
  adaptiveCornerCheck_split box_0001111010 true check_00011110100 check_00011110101

private def box_0001111011 : RayRectangle := box_000111101.half false true

private def pw193 := cornerPower qLo qHi (1166347/33554432:ℚ) (48715050411,48715050415) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (32388085/33554432:ℚ) (9454697788108,9454697788115) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (22137867/33554432:ℚ) (5172891823346,5172891823372) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (11416565/33554432:ℚ) (1810913363373,1810913363396) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw147,pw184,![pw193,pw194,pw195,pw196]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-5/8:ℚ) pw72.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw72 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap24Cap : ℚ := 4*(pw64.cert.values.hi)

private theorem gap24 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_uniform pw64 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0001111011 : Fin 3 → ℚ := ![(169725/524288:ℚ), (8519609/16777216:ℚ), (-785755/262144:ℚ)]

private def mixed_0001111011 : ℚ := (-77051/16384:ℚ)

private def form_0001111011 : CornerBilinear := cornerBilinearOf 1 shift_0001111011 mixed_0001111011

private theorem check_0001111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001111011) (cross:=mixed_0001111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001111011) (ps:=profiles) box_0001111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt36 pt29 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw122,pw31,pw16,pw47] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_000111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111101 :=
  adaptiveCornerCheck_split box_000111101 false check_0001111010 check_0001111011

private theorem check_00011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011110 :=
  adaptiveCornerCheck_split box_00011110 true check_000111100 check_000111101

private def box_00011111 : RayRectangle := box_0001111.half false true

private def pw197 := cornerPower qLo qHi (2827563/33554432:ℚ) (198250909544,198250909552) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (30726869/33554432:ℚ) (8697699019960,8697699019971) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (19604779/33554432:ℚ) (4266668150601,4266668150628) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (13949653/33554432:ℚ) (2487904538277,2487904538304) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw3,pw184,![pw197,pw198,pw199,pw200]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw18.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap26Cap : ℚ := 4*(pw46.cert.values.hi)

private theorem gap26 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_uniform pw46 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00011111 : Fin 3 → ℚ := ![(13623/65536:ℚ), (7304789/16777216:ℚ), (-3104031/2097152:ℚ)]

private def mixed_00011111 : ℚ := (-637985/262144:ℚ)

private def form_00011111 : CornerBilinear := cornerBilinearOf 1 shift_00011111 mixed_00011111

private theorem check_00011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011111) (cross:=mixed_00011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011111) (ps:=profiles) box_00011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt37 pt27 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw156,pw20,pw16,pw18] (by decide +kernel) (gx:=gap25Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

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

private def box_00100 : RayRectangle := box_0010.half true false

private def box_001000 : RayRectangle := box_00100.half false false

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

private def pw201 := cornerPower qLo qHi (296437/16777216:ℚ) (16668540023,16668540027) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (18577931/16777216:ℚ) (11753794605160,11753794605176) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (14976501/16777216:ℚ) (8353072182514,8353072182527) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw201,pw202,pw203,pw201]⟩

private def pw204 := cornerPower qLo qHi (1637783/16777216:ℚ) (250295582877,250295582886) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (19333737/16777216:ℚ) (12520659598718,12520659598740) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (14220695/16777216:ℚ) (7694867750442,7694867750458) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw204,pw205,pw206,pw204]⟩

private def pw207 := cornerPower qLo qHi (451535/4194304:ℚ) (292284812445,292284812455) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (4267057/4194304:ℚ) (10276313747523,10276313747528) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (3072975/4194304:ℚ) (6107594218608,6107594218632) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (597041/4194304:ℚ) (455074381469,455074381482) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw207,pw208,pw209,pw210]⟩

private def pw211 := cornerPower qLo qHi (6753657/33554432:ℚ) (788010210034,788010210051) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (35189383/33554432:ℚ) (10783211304984,10783211304993) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (23530873/33554432:ℚ) (5698210571644,5698210571669) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (1634951/33554432:ℚ) (83203317886,83203317892) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw7,pw17,![pw211,pw212,pw213,pw214]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw109.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw109 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw215 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def shift_0010001 : Fin 3 → ℚ := ![(1633583/4194304:ℚ), (4312075/8388608:ℚ), (-302535/262144:ℚ)]

private def mixed_0010001 : ℚ := (-458685/524288:ℚ)

private def form_0010001 : CornerBilinear := cornerBilinearOf 1 shift_0010001 mixed_0010001

private theorem check_0010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010001) (cross:=mixed_0010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010001) (ps:=profiles) box_0010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt40 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw32,pw19,pw215] (by decide +kernel) (gx:=gap0Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 true check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half false true

private def box_0010010 : RayRectangle := box_001001.half true false

private def box_00100100 : RayRectangle := box_0010010.half false false

private def box_001001000 : RayRectangle := box_00100100.half true false

private def box_0010010000 : RayRectangle := box_001001000.half false false

private def box_00100100000 : RayRectangle := box_0010010000.half true false

private theorem check_00100100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100000 :=
  adaptiveCornerCheck_omitted (r:=box_00100100000) (main:=1) ![⟨(5924903518724,5924903518747),
    (8451144436577,8451144436606),
    (8031758343689,8031758343724)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(13717421123,13717421127),
    (0,0),
    (1316872427980,1316872428031)⟩,⟨(1223172958066,1223172958086),
    (5064145854069,5064145854135),
    (4110497302741,4110497302810)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100100001 : RayRectangle := box_0010010000.half true true

private theorem check_00100100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100001 :=
  adaptiveCornerCheck_omitted (r:=box_00100100001) (main:=1) ![⟨(5924903518724,5924903518747),
    (8451144436577,8451144436606),
    (8031758343689,8031758343724)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(1003074095170,1003074095188),
    (4761456152524,4761456152591),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000 :=
  adaptiveCornerCheck_split box_0010010000 true check_00100100000 check_00100100001

private def box_0010010001 : RayRectangle := box_001001000.half false true

private def box_00100100010 : RayRectangle := box_0010010001.half true false

private def box_001001000100 : RayRectangle := box_00100100010.half true false

private def pw216 := cornerPower qLo qHi (748125/33554432:ℚ) (24098911016,24098911020) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (33330595/33554432:ℚ) (9894475814080,9894475814084) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (23292509/33554432:ℚ) (5606994857481,5606994857505) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (9737635/33554432:ℚ) (1407360489287,1407360489308) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw158,pw87,![pw216,pw217,pw218,pw219]⟩

private def pw220 := cornerPower qLo qHi (11731/262144:ℚ) (72704425666,72704425671) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (254509/262144:ℚ) (9542324674374,9542324674380) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (171475/262144:ℚ) (5103045287801,5103045287827) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (86573/262144:ℚ) (1727362461671,1727362461695) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw147,pw87,![pw220,pw221,pw222,pw223]⟩

private def gap28Cap : ℚ := 4*(pw176.cert.values.hi)

private theorem gap28 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_uniform pw176 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw224 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def shift_001001000100 : Fin 3 → ℚ := ![(169725/524288:ℚ), (8519609/16777216:ℚ), (-516247/262144:ℚ)]

private def mixed_001001000100 : ℚ := (-44317/16384:ℚ)

private def form_001001000100 : CornerBilinear := cornerBilinearOf 1 shift_001001000100 mixed_001001000100

private theorem check_001001000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001000100) (cross:=mixed_001001000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001000100) (ps:=profiles) box_001001000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt43 pt37 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw122,pw31,pw224,pw66] (by decide +kernel) (gx:=gap23Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_001001000101 : RayRectangle := box_00100100010.half true true

private def box_0010010001010 : RayRectangle := box_001001000101.half false false

private theorem check_0010010001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010001010 :=
  adaptiveCornerCheck_omitted (r:=box_0010010001010) (main:=1) ![⟨(5324253436601,5324253436627),
    (8031758343689,8031758343724),
    (7816141442623,7816141442661)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(26083779124,26083779128),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩,⟨(1520298809160,1520298809182),
    (5210760961746,5210760961811),
    (4761456152524,4761456152591)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010010001011 : RayRectangle := box_001001000101.half false true

private def pw225 := cornerPower qLo qHi (21/32:ℚ) (5129342821721,5129342821747) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (1113341/33554432:ℚ) (45253022250,45253022255) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (32965379/33554432:ℚ) (9723189638535,9723189638540) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (22609149/33554432:ℚ) (5348516426583,5348516426609) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (10420995/33554432:ℚ) (1567081298178,1567081298201) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw225,pw87,![pw226,pw227,pw228,pw229]⟩

private def pw230 := cornerPower qLo qHi (722729/16777216:ℚ) (68445723328,68445723333) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (16578775/16777216:ℚ) (9813180161800,9813180161804) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (11208489/16777216:ℚ) (5276642117757,5276642117783) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (5044439/16777216:ℚ) (1488664878872,1488664878894) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw225,pw64,![pw230,pw231,pw232,pw233]⟩

private def pw234 := cornerPower qLo qHi (924117/16777216:ℚ) (101051649533,101051649539) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (16377387/16777216:ℚ) (9624918640992,9624918640997) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (10885589/16777216:ℚ) (5037746657431,5037746657457) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (5367339/16777216:ℚ) (1642500770604,1642500770627) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw147,pw64,![pw234,pw235,pw236,pw237]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (-21/32:ℚ) (-5/8:ℚ) pw72.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((-21/32:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw72 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap30Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw177.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw177 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010010001011 : Fin 3 → ℚ := ![(75305/262144:ℚ), (4074377/8388608:ℚ), (-187751/131072:ℚ)]

private def mixed_0010010001011 : ℚ := (-14549/8192:ℚ)

private def form_0010010001011 : CornerBilinear := cornerBilinearOf 1 shift_0010010001011 mixed_0010010001011

private theorem check_0010010001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010010001011) (cross:=mixed_0010010001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010010001011) (ps:=profiles) box_0010010001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt46 pt44 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw122,pw31,pw167,pw66] (by decide +kernel) (gx:=gap29Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_001001000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000101 :=
  adaptiveCornerCheck_split box_001001000101 false check_0010010001010 check_0010010001011

private theorem check_00100100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100010 :=
  adaptiveCornerCheck_split box_00100100010 true check_001001000100 check_001001000101

private def box_00100100011 : RayRectangle := box_0010010001.half true true

private def box_001001000110 : RayRectangle := box_00100100011.half false false

private theorem check_001001000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000110 :=
  adaptiveCornerCheck_omitted (r:=box_001001000110) (main:=1) ![⟨(5324253436601,5324253436627),
    (8031758343689,8031758343724),
    (7816141442623,7816141442661)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(1339159542896,1339159542917),
    (5064145854069,5064145854135),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001001000111 : RayRectangle := box_00100100011.half false true

private def box_0010010001110 : RayRectangle := box_001001000111.half true false

private def pw238 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw239 := cornerPower qLo qHi (894723/16777216:ℚ) (96004841775,96004841781) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (16668925/16777216:ℚ) (9897889580328,9897889580332) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (11118339/16777216:ℚ) (5209534580888,5209534580914) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (4872445/16777216:ℚ) (1409022764347,1409022764369) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw225,pw238,![pw239,pw240,pw241,pw242]⟩

private def pw243 := cornerPower qLo qHi (1102105/16777216:ℚ) (133593928011,133593928018) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (16461543/16777216:ℚ) (9703425624984,9703425624989) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (10801433/16777216:ℚ) (4976157496063,4976157496089) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (5189351/16777216:ℚ) (1557013054635,1557013054658) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw147,pw238,![pw243,pw244,pw245,pw246]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (3/64:ℚ) pw137.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw137 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010010001110 : Fin 3 → ℚ := ![(9093/32768:ℚ), (4032467/8388608:ℚ), (-41699/32768:ℚ)]

private def mixed_0010010001110 : ℚ := (-2997/2048:ℚ)

private def form_0010010001110 : CornerBilinear := cornerBilinearOf 1 shift_0010010001110 mixed_0010010001110

private theorem check_0010010001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010010001110) (cross:=mixed_0010010001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010010001110) (ps:=profiles) box_0010010001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt48 pt47 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw156,pw31,pw167,pw66] (by decide +kernel) (gx:=gap29Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_0010010001111 : RayRectangle := box_001001000111.half true true

private theorem check_0010010001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010001111 :=
  adaptiveCornerCheck_omitted (r:=box_0010010001111) (main:=1) ![⟨(4937128221282,4937128221309),
    (7816141442623,7816141442661),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(99907920551,99907920557),
    (1669361864012,1669361864069),
    (1975308641971,1975308642033)⟩,⟨(1520298809160,1520298809182),
    (5210760961746,5210760961811),
    (4761456152524,4761456152591)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001001000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000111 :=
  adaptiveCornerCheck_split box_001001000111 true check_0010010001110 check_0010010001111

private theorem check_00100100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100011 :=
  adaptiveCornerCheck_split box_00100100011 false check_001001000110 check_001001000111

private theorem check_0010010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010001 :=
  adaptiveCornerCheck_split box_0010010001 true check_00100100010 check_00100100011

private theorem check_001001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000 :=
  adaptiveCornerCheck_split box_001001000 false check_0010010000 check_0010010001

private def box_001001001 : RayRectangle := box_00100100.half true true

private theorem check_001001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001001 :=
  adaptiveCornerCheck_omitted (r:=box_001001001) (main:=1) ![⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(899171284973,899171284991),
    (5064145854069,5064145854135),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100 :=
  adaptiveCornerCheck_split box_00100100 true check_001001000 check_001001001

private def box_00100101 : RayRectangle := box_0010010.half false true

private def box_001001010 : RayRectangle := box_00100101.half true false

private def box_0010010100 : RayRectangle := box_001001010.half false false

private def box_00100101000 : RayRectangle := box_0010010100.half true false

private def pw247 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.1)

private def pw248 := cornerPower qLo qHi (1967829/33554432:ℚ) (111609862236,111609862243) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (31586603/33554432:ℚ) (9086560809973,9086560809982) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (20842197/33554432:ℚ) (4701317900073,4701317900100) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (12712235/33554432:ℚ) (2147306112854,2147306112879) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw247,pw184,![pw248,pw249,pw250,pw251]⟩

private def pw252 := cornerPower qLo qHi (1348239/16777216:ℚ) (183882558863,183882558871) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (15953265/16777216:ℚ) (9232862508547,9232862508555) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (10261135/16777216:ℚ) (4587453585316,4587453585343) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (5991793/16777216:ℚ) (1955524508186,1955524508211) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw247,pw64,![pw252,pw253,pw254,pw255]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-9/16:ℚ) pw50.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-9/16:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw50 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap33Cap : ℚ := 4*(pw87.cert.values.hi)

private theorem gap33 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_uniform pw87 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00100101000 : Fin 3 → ℚ := ![(123547/524288:ℚ), (7596049/16777216:ℚ), (-625219/524288:ℚ)]

private def mixed_00100101000 : ℚ := (-23381/16384:ℚ)

private def form_00100101000 : CornerBilinear := cornerBilinearOf 1 shift_00100101000 mixed_00100101000

private theorem check_00100101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100101000) (cross:=mixed_00100101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100101000) (ps:=profiles) box_00100101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt47 pt50 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw156,pw31,pw167,pw157] (by decide +kernel) (gx:=gap32Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_00100101001 : RayRectangle := box_0010010100.half true true

private def pw256 := cornerPower qLo qHi (2567975/33554432:ℚ) (170188292642,170188292650) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (33083609/33554432:ℚ) (9778518593382,9778518593386) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (21442343/33554432:ℚ) (4917679411196,4917679411222) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (10014937/33554432:ℚ) (1471409460675,1471409460697) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw147,pw46,![pw256,pw257,pw258,pw259]⟩

private def pw260 := cornerPower qLo qHi (3450635/33554432:ℚ) (271827516370,271827516380) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (32200949/33554432:ℚ) (9368260013813,9368260013821) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (20227851/33554432:ℚ) (4483580910770,4483580910797) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (11229429/33554432:ℚ) (1764091719025,1764091719048) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw247,pw46,![pw260,pw261,pw262,pw263]⟩

private def gap34Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw137.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw137 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw264 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def shift_00100101001 : Fin 3 → ℚ := ![(58687/262144:ℚ), (7510443/16777216:ℚ), (-539613/524288:ℚ)]

private def mixed_00100101001 : ℚ := (-2151/2048:ℚ)

private def form_00100101001 : CornerBilinear := cornerBilinearOf 1 shift_00100101001 mixed_00100101001

private theorem check_00100101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100101001) (cross:=mixed_00100101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100101001) (ps:=profiles) box_00100101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt52 pt51 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw31,pw264,pw47] (by decide +kernel) (gx:=gap32Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private theorem check_0010010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010100 :=
  adaptiveCornerCheck_split box_0010010100 true check_00100101000 check_00100101001

private def box_0010010101 : RayRectangle := box_001001010.half false true

private def pw265 := cornerPower qLo qHi (4369549/33554432:ℚ) (395195193052,395195193064) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (31282035/33554432:ℚ) (8948085703374,8948085703384) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (19049613/33554432:ℚ) (4076760521885,4076760521912) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (12407667/33554432:ℚ) (2066338552716,2066338552741) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw3,pw46,![pw265,pw266,pw267,pw268]⟩

private def gap35Cap : ℚ := cornerBlendUpper qHi (-9/16:ℚ) (-1/2:ℚ) pw18.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((-9/16:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap36Cap : ℚ := 4*(pw64.cert.values.hi)

private theorem gap36 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_uniform pw64 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0010010101 : Fin 3 → ℚ := ![(94421/524288:ℚ), (7071781/16777216:ℚ), (-483425/524288:ℚ)]

private def mixed_0010010101 : ℚ := (-14795/16384:ℚ)

private def form_0010010101 : CornerBilinear := cornerBilinearOf 1 shift_0010010101 mixed_0010010101

private theorem check_0010010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010010101) (cross:=mixed_0010010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010010101) (ps:=profiles) box_0010010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt53 pt38 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw215,pw20,pw72,pw67] (by decide +kernel) (gx:=gap35Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private theorem check_001001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001010 :=
  adaptiveCornerCheck_split box_001001010 false check_0010010100 check_0010010101

private def box_001001011 : RayRectangle := box_00100101.half true true

private def box_0010010110 : RayRectangle := box_001001011.half false false

private def box_00100101100 : RayRectangle := box_0010010110.half false false

private theorem check_00100101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100101100 :=
  adaptiveCornerCheck_omitted (r:=box_00100101100) (main:=1) ![⟨(4560896427484,4560896427511),
    (7596218781107,7596218781148),
    (7371682281898,7371682281942)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(1458978784957,1458978784979),
    (5354505562457,5354505562521),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100101101 : RayRectangle := box_0010010110.half false true

private def pw269 := cornerPower qLo qHi (19/32:ℚ) (4376936354876,4376936354903) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (1502143/16777216:ℚ) (218245672301,218245672310) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (16323649/16777216:ℚ) (9574911069504,9574911069509) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (10415039/16777216:ℚ) (4696985904264,4696985904291) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (5313601/16777216:ℚ) (1616512842973,1616512842996) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw269,pw46,![pw270,pw271,pw272,pw273]⟩

private def pw274 := cornerPower qLo qHi (4544205/33554432:ℚ) (420523022995,420523023007) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (33204531/33554432:ℚ) (9835227110609,9835227110614) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (20272845/33554432:ℚ) (4499398169807,4499398169834) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (9087283/33554432:ℚ) (1261321126888,1261321126909) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw269,pw15,![pw274,pw275,pw276,pw277]⟩

private def pw278 := cornerPower qLo qHi (5013891/33554432:ℚ) (491467244711,491467244724) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (32734845/33554432:ℚ) (9615638605001,9615638605007) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (19693955/33554432:ℚ) (4297469584588,4297469584616) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (9666173/33554432:ℚ) (1391025762351,1391025762372) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw247,pw15,![pw278,pw279,pw280,pw281]⟩

private def gap37Cap : ℚ := cornerBlendUpper qHi (-19/32:ℚ) (-9/16:ℚ) pw50.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((-19/32:ℚ):ℝ) ((-9/16:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw50 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap38Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw122.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw122 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100101101 : Fin 3 → ℚ := ![(25319/131072:ℚ), (7275621/16777216:ℚ), (-467373/524288:ℚ)]

private def mixed_00100101101 : ℚ := (-23337/32768:ℚ)

private def form_00100101101 : CornerBilinear := cornerBilinearOf 1 shift_00100101101 mixed_00100101101

private theorem check_00100101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100101101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100101101) (cross:=mixed_00100101101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100101101) (ps:=profiles) box_00100101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt56 pt53 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw215,pw31,pw72,pw66] (by decide +kernel) (gx:=gap37Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private theorem check_0010010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010110 :=
  adaptiveCornerCheck_split box_0010010110 false check_00100101100 check_00100101101

private def box_0010010111 : RayRectangle := box_001001011.half false true

private def pw282 := cornerPower qLo qHi (373317/2097152:ℚ) (648616455989,648616456004) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (1985979/2097152:ℚ) (9172913636858,9172913636866) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (1159749/2097152:ℚ) (3910598165971,3910598165999) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (675259/2097152:ℚ) (1659379055850,1659379055873) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw282,pw283,pw284,pw285]⟩

private def shift_0010010111 : Fin 3 → ℚ := ![(169929/1048576:ℚ), (3491007/8388608:ℚ), (-877083/1048576:ℚ)]

private def mixed_0010010111 : ℚ := (-40267/65536:ℚ)

private def form_0010010111 : CornerBilinear := cornerBilinearOf 1 shift_0010010111 mixed_0010010111

private theorem check_0010010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010010111) (cross:=mixed_0010010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010010111) (ps:=profiles) box_0010010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt57 pt54 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw31,pw72,pw47] (by decide +kernel) (gx:=gap35Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private theorem check_001001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001011 :=
  adaptiveCornerCheck_split box_001001011 false check_0010010110 check_0010010111

private theorem check_00100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100101 :=
  adaptiveCornerCheck_split box_00100101 true check_001001010 check_001001011

private theorem check_0010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010 :=
  adaptiveCornerCheck_split box_0010010 false check_00100100 check_00100101

private def box_0010011 : RayRectangle := box_001001.half true true

private def box_00100110 : RayRectangle := box_0010011.half false false

private theorem check_00100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100110 :=
  adaptiveCornerCheck_omitted (r:=box_00100110) (main:=1) ![⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100111 : RayRectangle := box_0010011.half false true

private theorem check_00100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100111 :=
  adaptiveCornerCheck_omitted (r:=box_00100111) (main:=1) ![⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(1111111111109,1111111111128),
    (5634096291049,5634096291111),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010011 :=
  adaptiveCornerCheck_split box_0010011 false check_00100110 check_00100111

private theorem check_001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_split box_001001 true check_0010010 check_0010011

private theorem check_00100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 false check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half true true

private def box_001010 : RayRectangle := box_00101.half false false

private def pw286 := cornerPower qLo qHi (4793223/16777216:ℚ) (1372885027935,1372885027956) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (20372601/16777216:ℚ) (13603619401470,13603619401501) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (13181831/16777216:ℚ) (6823142471345,6823142471366) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw286,pw287,pw288,pw286]⟩

private def pw289 := cornerPower qLo qHi (13449369/33554432:ℚ) (2347976991577,2347976991603) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (36882279/33554432:ℚ) (11616920401967,11616920401982) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (21837977/33554432:ℚ) (5062267350628,5062267350654) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (5060761/33554432:ℚ) (498768842448,498768842461) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw289,pw290,pw291,pw292]⟩

private def gap39Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw65.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw65 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw293 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.1)

private def shift_001010 : Fin 3 → ℚ := ![(1101045/4194304:ℚ), (3719747/8388608:ℚ), (-114247/131072:ℚ)]

private def mixed_001010 : ℚ := (-6013/16384:ℚ)

private def form_001010 : CornerBilinear := cornerBilinearOf 1 shift_001010 mixed_001010

private theorem check_001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001010) (cross:=mixed_001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001010) (ps:=profiles) box_001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt59 pt42 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw157,pw293,pw30,pw178] (by decide +kernel) (gx:=gap0Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private def box_001011 : RayRectangle := box_00101.half false true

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
  adaptiveCornerCheck_split box_00101 false check_001010 check_001011

private theorem check_0010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 true check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def pw294 := cornerPower qLo qHi (729859/1048576:ℚ) (5631042462083,5631042462108) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (1367293/1048576:ℚ) (15229492662122,15229492662168) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw294,pw295,pw294,pw294]⟩

private def pw296 := cornerPower qLo qHi (6934525/8388608:ℚ) (7395475566955,7395475566973) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (9842691/8388608:ℚ) (12883514743227,12883514743252) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (4837373/8388608:ℚ) (4178944965541,4178944965568) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw296,pw297,pw298,pw298]⟩

private def gap40Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw18.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw299 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.1)

private def shift_00110 : Fin 3 → ℚ := ![(425535/2097152:ℚ), (1896719/4194304:ℚ), (-3729595/4194304:ℚ)]

private def mixed_00110 : ℚ := (-519689/2097152:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 1 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt61 pt60 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw123,pw299,pw99,pw224] (by decide +kernel) (gx:=gap0Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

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

private def box_01000 : RayRectangle := box_0100.half true false

private def pw300 := cornerPower qLo qHi (17995711/33554432:ℚ) (3725112981763,3725112981791) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (23947329/33554432:ℚ) (5858877102798,5858877102822) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (43161535/33554432:ℚ) (14904275806407,14904275806450) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw17,pw0,![pw300,pw300,pw301,pw302]⟩

private def pw303 := cornerPower qLo qHi (4371679/33554432:ℚ) (395500569505,395500569516) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (21148895/33554432:ℚ) (4811438216790,4811438216817) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (20794145/33554432:ℚ) (4684150143900,4684150143927) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (29537503/33554432:ℚ) (8170167075254,8170167075268) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw17,pw3,![pw303,pw304,pw305,pw306]⟩

private def shift_01000 : Fin 3 → ℚ := ![(376059/2097152:ℚ), (4082677/16777216:ℚ), (-5104569/8388608:ℚ)]

private def mixed_01000 : ℚ := (130855/2097152:ℚ)

private def form_01000 : CornerBilinear := cornerBilinearOf 1 shift_01000 mixed_01000

private theorem check_01000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01000) (cross:=mixed_01000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01000) (ps:=profiles) box_01000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt5 pt63 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw264,pw16,pw30,pw299] (by decide +kernel) (gx:=gap8Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_01001 : RayRectangle := box_0100.half true true

private def pw307 := cornerPower qLo qHi (6627763/33554432:ℚ) (764855657585,764855657601) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (26926669/33554432:ℚ) (7055527303562,7055527303582) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (15016371/33554432:ℚ) (2796114968904,2796114968931) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (18538061/33554432:ℚ) (3904613138123,3904613138151) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw17,pw184,![pw307,pw308,pw309,pw310]⟩

private def gap41Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap41 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01001 : Fin 3 → ℚ := ![(49263/524288:ℚ), (6349253/16777216:ℚ), (-2837993/8388608:ℚ)]

private def mixed_01001 : ℚ := (-227159/2097152:ℚ)

private def form_01001 : CornerBilinear := cornerBilinearOf 1 shift_01001 mixed_01001

private theorem check_01001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01001) (cross:=mixed_01001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01001) (ps:=profiles) box_01001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt38 pt64 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw65,pw89,pw29,pw19] (by decide +kernel) (gx:=gap8Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private theorem check_0100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_split box_0100 true check_01000 check_01001

private def box_0101 : RayRectangle := box_010.half false true

private def pw311 := cornerPower qLo qHi (3576135/8388608:ℚ) (2588966511468,2588966511495) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (4812473/8388608:ℚ) (4144902530820,4144902530848) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (11964743/8388608:ℚ) (17555878791969,17555878792038) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw184,pw0,![pw311,pw311,pw312,pw313]⟩

private def pw314 := cornerPower qLo qHi (11144999/33554432:ℚ) (1743115742956,1743115742980) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (22409433/33554432:ℚ) (5273827521843,5273827521869) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw184,pw184,![pw314,pw315,pw314,pw315]⟩

private def gap42Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap42 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap43Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap43 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw316 := cornerPower (2-qHi) (2-qLo) (16/23:ℚ) (8601750288023,8601750288059) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.1)

private def shift_0101 : Fin 3 → ℚ := ![(-80733/1048576:ℚ), (5632217/16777216:ℚ), (-8672323/16777216:ℚ)]

private def mixed_0101 : ℚ := (-826065/4194304:ℚ)

private def form_0101 : CornerBilinear := cornerBilinearOf 1 shift_0101 mixed_0101

private theorem check_0101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101) (cross:=mixed_0101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101) (ps:=profiles) box_0101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt65 pt66 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw50,pw99,pw224,pw316] (by decide +kernel) (gx:=gap42Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private theorem check_010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def box_011000 : RayRectangle := box_01100.half true false

private def box_0110000 : RayRectangle := box_011000.half true false

private def pw317 := cornerPower qLo qHi (5016021/16777216:ℚ) (1475394606666,1475394606688) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (13858347/16777216:ℚ) (7386431872894,7386431872912) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (7113173/16777216:ℚ) (2566571591246,2566571591272) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (7566891/16777216:ℚ) (2830845289030,2830845289057) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw17,pw15,![pw317,pw318,pw319,pw320]⟩

private def gap44Cap : ℚ := 4*(pw46.cert.values.hi)

private theorem gap44 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_uniform pw46 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw321 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0110000 : Fin 3 → ℚ := ![(49263/524288:ℚ), (6349253/16777216:ℚ), (-1565897/2097152:ℚ)]

private def mixed_0110000 : ℚ := (-129385/262144:ℚ)

private def form_0110000 : CornerBilinear := cornerBilinearOf 1 shift_0110000 mixed_0110000

private theorem check_0110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110000) (cross:=mixed_0110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110000) (ps:=profiles) box_0110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt58 pt65 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw178,pw20,pw321,pw50] (by decide +kernel) (gx:=gap8Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private def box_0110001 : RayRectangle := box_011000.half true true

private def pw322 := cornerPower qLo qHi (9299225/33554432:ℚ) (1308264112585,1308264112606) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (32643815/33554432:ℚ) (9573292071104,9573292071109) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (17687833/33554432:ℚ) (3624608768185,3624608768213) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (7477991/33554432:ℚ) (926104505323,926104505341) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw322,pw323,pw324,pw325]⟩

private def pw326 := cornerPower qLo qHi (3382693/8388608:ℚ) (2370541133466,2370541133492) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (7103067/8388608:ℚ) (7682383558680,7682383558696) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (2908763/8388608:ℚ) (1866149666906,1866149666930) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw17,pw17,![pw326,pw327,pw326,pw328]⟩

private def shift_0110001 : Fin 3 → ℚ := ![(307911/4194304:ℚ), (6357511/16777216:ℚ), (-1574155/2097152:ℚ)]

private def mixed_0110001 : ℚ := (-172577/524288:ℚ)

private def form_0110001 : CornerBilinear := cornerBilinearOf 1 shift_0110001 mixed_0110001

private theorem check_0110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110001) (cross:=mixed_0110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110001) (ps:=profiles) box_0110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt69 pt68 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw157,pw31,pw50,pw48] (by decide +kernel) (gx:=gap8Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000 :=
  adaptiveCornerCheck_split box_011000 true check_0110000 check_0110001

private def box_011001 : RayRectangle := box_01100.half true true

private def box_0110010 : RayRectangle := box_011001.half false false

private theorem check_0110010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110010 :=
  adaptiveCornerCheck_omitted (r:=box_0110010) (main:=1) ![⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(704262036380,704262036395),
    (5634096291049,5634096291111),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0110011 : RayRectangle := box_011001.half false true

private def pw329 := cornerPower qLo qHi (5690723/16777216:ℚ) (1802092069936,1802092069960) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (15280797/16777216:ℚ) (8623665578419,8623665578431) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (7787875/16777216:ℚ) (2962992379045,2962992379072) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (4795037/16777216:ℚ) (1373708617576,1373708617597) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw33,pw17,![pw329,pw330,pw331,pw332]⟩

private def pw333 := cornerPower qLo qHi (18373245/33554432:ℚ) (3849734935766,3849734935793) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (31958403/33554432:ℚ) (9256665062942,9256665062950) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (14178941/33554432:ℚ) (2553029694733,2553029694759) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (2598275/33554432:ℚ) (173381993750,173381993758) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw33,pw3,![pw333,pw334,pw335,pw336]⟩

private def pw337 := cornerPower qLo qHi (20569407/33554432:ℚ) (4604165214144,4604165214171) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (29762241/33554432:ℚ) (8268912512830,8268912512844) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (12180799/33554432:ℚ) (2006776610157,2006776610182) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (4596417/33554432:ℚ) (428206820345,428206820357) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw17,pw3,![pw337,pw338,pw339,pw340]⟩

private def shift_0110011 : Fin 3 → ℚ := ![(-2669/1048576:ℚ), (6080099/16777216:ℚ), (-2938003/4194304:ℚ)]

private def mixed_0110011 : ℚ := (-11709/131072:ℚ)

private def form_0110011 : CornerBilinear := cornerBilinearOf 1 shift_0110011 mixed_0110011

private theorem check_0110011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110011) (cross:=mixed_0110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110011) (ps:=profiles) box_0110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt71 pt72 pt70 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw72,pw20,pw48,pw47] (by decide +kernel) (gx:=gap6Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private theorem check_011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011001 :=
  adaptiveCornerCheck_split box_011001 false check_0110010 check_0110011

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

private def pw341 := cornerPower qLo qHi (25155899/33554432:ℚ) (6334396778377,6334396778399) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (25175749/33554432:ℚ) (6342320790522,6342320790544) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (8378683/33554432:ℚ) (1109028219075,1109028219094) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (8398533/33554432:ℚ) (1113195445211,1113195445231) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw184,pw3,![pw341,pw342,pw343,pw344]⟩

private def gap45Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap45 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01110 : Fin 3 → ℚ := ![(-80733/1048576:ℚ), (5632217/16777216:ℚ), (-1405573/2097152:ℚ)]

private def mixed_01110 : ℚ := (-8657/262144:ℚ)

private def form_01110 : CornerBilinear := cornerBilinearOf 1 shift_01110 mixed_01110

private theorem check_01110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01110) (cross:=mixed_01110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01110) (ps:=profiles) box_01110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt73 pt67 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw19,pw48,pw167] (by decide +kernel) (gx:=gap42Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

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

private def pw345 := cornerPower qLo qHi (6976071/33554432:ℚ) (829536052047,829536052064) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (9801145/33554432:ℚ) (1421936540726,1421936540747) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (57307719/33554432:ℚ) (23358529777548,23358529777684) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw345,pw345,pw346,pw347]⟩

private def pw348 := cornerPower qLo qHi (20316573/33554432:ℚ) (4514790066881,4514790066908) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (13237859/33554432:ℚ) (2289721722515,2289721722541) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (3539357/33554432:ℚ) (282988103714,282988103724) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (30015075/33554432:ℚ) (8380525237907,8380525237919) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw3,pw184,![pw348,pw349,pw350,pw351]⟩

private def pw352 := cornerPower (2-qHi) (2-qLo) (32/55:ℚ) (7986893704408,7986893704457) (HlawkaLower.criticalCornerPowers.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_100 : Fin 3 → ℚ := ![(-391483/4194304:ℚ), (5632217/16777216:ℚ), (-8672323/16777216:ℚ)]

private def mixed_100 : ℚ := (-1843105/8388608:ℚ)

private def form_100 : CornerBilinear := cornerBilinearOf 1 shift_100 mixed_100

private theorem check_100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100) (cross:=mixed_100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100) (ps:=profiles) box_100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt67 pt75 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw72,pw167,pw321,pw352] (by decide +kernel) (gx:=gap45Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private def box_101 : RayRectangle := box_10.half true true

private def pw353 := cornerPower qLo qHi (40071697/33554432:ℚ) (13248946327353,13248946327381) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (27037167/33554432:ℚ) (7101472583926,7101472583945) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (6517265/33554432:ℚ) (744743527087,744743527103) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw184,pw0,![pw353,pw354,pw355,pw355]⟩

private def pw356 := cornerPower qLo qHi (25602483/16777216:ℚ) (19540658211805,19540658211896) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (7951949/16777216:ℚ) (3062539915846,3062539915873) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (436659/16777216:ℚ) (30796695185,30796695189) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw356,pw357,pw358,pw358]⟩

private def gap46Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap46 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw359 := cornerPower (2-qHi) (2-qLo) (32/49:ℚ) (8379130004937,8379130004978) (by decide +kernel)

private def shift_101 : Fin 3 → ℚ := ![(-391483/4194304:ℚ), (5632217/16777216:ℚ), (-6074741/8388608:ℚ)]

private def mixed_101 : ℚ := (-1961695/8388608:ℚ)

private def form_101 : CornerBilinear := cornerBilinearOf 1 shift_101 mixed_101

private theorem check_101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101) (cross:=mixed_101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101) (ps:=profiles) box_101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt77 pt76 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw359,pw99,pw66,pw19] (by decide +kernel) (gx:=gap45Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel) hx hy)

private theorem check_10 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 true check_100 check_101

private def box_11 : RayRectangle := box_1.half false true

private def pw360 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw361 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt79 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw360,pw360,pw360,pw361]⟩

private def pw362 := cornerPower qLo qHi (63526931/33554432:ℚ) (27501998785476,27501998785666) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (3581933/33554432:ℚ) (288402505129,288402505139) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw362,pw363,pw363,pw363]⟩

private def gap47Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap47 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw364 := cornerPower (2-qHi) (2-qLo) (32/61:ℚ) (7650940999994,7650941000050) (HlawkaLower.criticalCornerPowers.2.2.2.2.2.1.2.2.2.2.2.1)

private def pw365 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_11 : Fin 3 → ℚ := ![(-2546825/16777216:ℚ), (4324789/16777216:ℚ), (-4826679/8388608:ℚ)]

private def mixed_11 : ℚ := (-5319889/16777216:ℚ)

private def form_11 : CornerBilinear := cornerBilinearOf 1 shift_11 mixed_11

private theorem check_11 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11) (cross:=mixed_11)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11) (ps:=profiles) box_11 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt78 pt79 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw364,pw18,pw178,pw365] (by decide +kernel) (gx:=gap40Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel) hx hy)

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 false check_10 check_11

private theorem check_root : AdaptiveCornerCheck 1 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(69/440:ℚ), (173/440:ℚ), (9/20:ℚ), (0:ℚ)], ![(621/4000:ℚ), (1557/4000:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(223/1584:ℚ), (3241/7920:ℚ), (9/20:ℚ), (0:ℚ)], ![(223/1600:ℚ), (3241/8000:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(223/1584:ℚ), (173/440:ℚ), (3691/7920:ℚ), (0:ℚ)], ![(223/1600:ℚ), (1557/4000:ℚ), (3691/8000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (3241/7920:ℚ), (3691/7920:ℚ), (0:ℚ)], ![(247/2000:ℚ), (3241/8000:ℚ), (3691/8000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(9/20:ℚ), (173/440:ℚ), (69/440:ℚ)], ![(2570128394551/5808000000000:ℚ), (50211045713647/127776000000000:ℚ), (21022129606231/127776000000000:ℚ)], ![(9/20:ℚ), (3241/7920:ℚ), (223/1584:ℚ)], ![(92687343880297/209088000000000:ℚ), (3753241301741497/9199872000000000:ℚ), (91225837835029/613324800000000:ℚ)], ![(3691/7920:ℚ), (173/440:ℚ), (223/1584:ℚ)], ![(4204919725757197/9199872000000000:ℚ), (1812229937966059/4599936000000000:ℚ), (91366159887379/613324800000000:ℚ)], ![(3691/7920:ℚ), (3241/7920:ℚ), (247/1980:ℚ)], ![(468045949639619/1022208000000000:ℚ), (418093328169569/1022208000000000:ℚ), (34017180547703/255552000000000:ℚ)]]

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


end HlawkaExplicitHighZeroBox11100Ray1
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(139/1980:ℚ), (1181/2640:ℚ), (3821/7920:ℚ), (0:ℚ)], ![(139/2000:ℚ), (3543/8000:ℚ), (3821/8000:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (329/720:ℚ), (3821/7920:ℚ), (0:ℚ)], ![(3/50:ℚ), (3619/8000:ℚ), (3821/8000:ℚ), (1/100:ℚ)], ![(259/3960:ℚ), (1181/2640:ℚ), (3859/7920:ℚ), (0:ℚ)], ![(259/4000:ℚ), (3543/8000:ℚ), (3859/8000:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (3581/7920:ℚ), (3859/7920:ℚ), (0:ℚ)], ![(3/50:ℚ), (3581/8000:ℚ), (3859/8000:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(3821/7920:ℚ), (1181/2640:ℚ), (139/1980:ℚ)], ![(3980134131/8388608000:ℚ), (3742997933/8388608000:ℚ), (20796123/262144000:ℚ)], ![(3821/7920:ℚ), (329/720:ℚ), (2/33:ℚ)], ![(3980245521/8388608000:ℚ), (3822521829/8388608000:ℚ), (11716813/167772160:ℚ)], ![(3859/7920:ℚ), (1181/2640:ℚ), (259/3960:ℚ)], ![(1002064191/2097152000:ℚ), (3754690473/8388608000:ℚ), (625660763/8388608000:ℚ)], ![(3859/7920:ℚ), (3581/7920:ℚ), (2/33:ℚ)], ![(4020089069/8388608000:ℚ), (1891339023/4194304000:ℚ), (117168177/1677721600:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(69/440:ℚ), (173/440:ℚ), (9/20:ℚ), (0:ℚ)], ![(621/4000:ℚ), (1557/4000:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(223/1584:ℚ), (3241/7920:ℚ), (9/20:ℚ), (0:ℚ)], ![(223/1600:ℚ), (3241/8000:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(223/1584:ℚ), (173/440:ℚ), (3691/7920:ℚ), (0:ℚ)], ![(223/1600:ℚ), (1557/4000:ℚ), (3691/8000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (3241/7920:ℚ), (3691/7920:ℚ), (0:ℚ)], ![(247/2000:ℚ), (3241/8000:ℚ), (3691/8000:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(9/20:ℚ), (173/440:ℚ), (69/440:ℚ)], ![(2570128394551/5808000000000:ℚ), (50211045713647/127776000000000:ℚ), (21022129606231/127776000000000:ℚ)], ![(9/20:ℚ), (3241/7920:ℚ), (223/1584:ℚ)], ![(92687343880297/209088000000000:ℚ), (3753241301741497/9199872000000000:ℚ), (91225837835029/613324800000000:ℚ)], ![(3691/7920:ℚ), (173/440:ℚ), (223/1584:ℚ)], ![(4204919725757197/9199872000000000:ℚ), (1812229937966059/4599936000000000:ℚ), (91366159887379/613324800000000:ℚ)], ![(3691/7920:ℚ), (3241/7920:ℚ), (247/1980:ℚ)], ![(468045949639619/1022208000000000:ℚ), (418093328169569/1022208000000000:ℚ), (34017180547703/255552000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  refine ⟨?_,?_⟩
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox10101110Ray1.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox11100Ray1.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj

#print axioms solution

