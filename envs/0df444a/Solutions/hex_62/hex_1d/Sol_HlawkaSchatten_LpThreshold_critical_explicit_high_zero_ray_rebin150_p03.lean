-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p03
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:32:44.119727+00:00
-- url     : https://prove2.me/submissions/57a20dfb-8f5d-44be-936c-072ee341d5c3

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

namespace HlawkaExplicitHighZeroBox11000Ray2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(69/440:ℚ), (173/440:ℚ), (9/20:ℚ), (0:ℚ)],![(9/20:ℚ), (173/440:ℚ), (69/440:ℚ)]⟩,
  ⟨![(621/4000:ℚ), (1557/4000:ℚ), (891/2000:ℚ), (1/100:ℚ)],![(2570128394551/5808000000000:ℚ), (50211045713647/127776000000000:ℚ), (21022129606231/127776000000000:ℚ)]⟩,
  ⟨![(69/440:ℚ), (367/990:ℚ), (1871/3960:ℚ), (0:ℚ)],![(1871/3960:ℚ), (367/990:ℚ), (69/440:ℚ)]⟩,
  ⟨![(621/4000:ℚ), (367/1000:ℚ), (1871/4000:ℚ), (1/100:ℚ)],![(531152530375451/1149984000000000:ℚ), (35760327525029/95832000000000:ℚ), (189707539324201/1149984000000000:ℚ)]⟩,
  ⟨![(133/990:ℚ), (173/440:ℚ), (1871/3960:ℚ), (0:ℚ)],![(1871/3960:ℚ), (173/440:ℚ), (133/990:ℚ)]⟩,
  ⟨![(133/1000:ℚ), (1557/4000:ℚ), (1871/4000:ℚ), (1/100:ℚ)],![(532301084858579/1149984000000000:ℚ), (453556338774073/1149984000000000:ℚ), (13677214697279/95832000000000:ℚ)]⟩
]

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 2 p.weights p.coefficients)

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

private def box_00 : RayRectangle := box_0.half true false

private def box_000 : RayRectangle := box_00.half false false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.1)

private def pw1 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw2 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw1,pw2]⟩

private def pw3 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw4 := cornerPower qLo qHi (1294197/4194304:ℚ) (1551042924004,1551042924026) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (2900107/4194304:ℚ) (5572066418014,5572066418039) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (5488501/4194304:ℚ) (15314889286171,15314889286217) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw8 := cornerPower qLo qHi (1789321/8388608:ℚ) (863947914491,863947914508) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (2404983/8388608:ℚ) (1380493580776,1380493580797) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (14372233/8388608:ℚ) (23475706682378,23475706682515) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (1252625/2097152:ℚ) (4418464714366,4418464714393) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (844527/2097152:ℚ) (2365450509646,2365450509672) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (204049/2097152:ℚ) (248991015112,248991015121) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (2301201/2097152:ℚ) (11585453818750,11585453818764) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def pw15 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def pw16 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap1Cap : ℚ := 4*(pw7.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw7 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def pw18 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def pw19 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def pw20 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_000 : Fin 3 → ℚ := ![(-162477/1048576:ℚ), (1387365/16777216:ℚ), (-1619151/2097152:ℚ)]

private def mixed_000 : ℚ := (-2505135/8388608:ℚ)

private def form_000 : CornerBilinear := cornerBilinearOf 2 shift_000 mixed_000

private theorem check_000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000) (cross:=mixed_000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000) (ps:=profiles) box_000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw18,pw19,pw20] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_001 : RayRectangle := box_00.half false true

private def box_0010 : RayRectangle := box_001.half true false

private def pw21 := cornerPower qLo qHi (7972263/16777216:ℚ) (3074949203959,3074949203986) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (416345/16777216:ℚ) (28557009532,28557009536) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (24749479/16777216:ℚ) (18518885227007,18518885227087) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw21,pw22,pw22,pw23]⟩

private def pw24 := cornerPower qLo qHi (3666851/8388608:ℚ) (2693827655207,2693827655234) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (4721757/8388608:ℚ) (4021750508634,4021750508662) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (12055459/8388608:ℚ) (17767316816568,17767316816640) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw24,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (22159037/33554432:ℚ) (5180734402461,5180734402487) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (5381821/33554432:ℚ) (549843488938,549843488952) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (11395395/33554432:ℚ) (1805593917387,1805593917411) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (38936253/33554432:ℚ) (12658881521922,12658881521945) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw27,pw28,pw29,pw30]⟩

private def gap2Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw31 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def pw32 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def pw33 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw34 := cornerPower (2-qHi) (2-qLo) (32/55:ℚ) (7986893704408,7986893704457) (HlawkaLower.criticalCornerPowers.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_0010 : Fin 3 → ℚ := ![(1734853/4194304:ℚ), (896975/8388608:ℚ), (-6436727/8388608:ℚ)]

private def mixed_0010 : ℚ := (1295609/4194304:ℚ)

private def form_0010 : CornerBilinear := cornerBilinearOf 2 shift_0010 mixed_0010

private theorem check_0010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010) (cross:=mixed_0010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010) (ps:=profiles) box_0010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw32,pw33,pw34] (by decide +kernel) (gx:=gap2Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def pw35 := cornerPower qLo qHi (4670583/8388608:ℚ) (3952885450368,3952885450396) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (476279/8388608:ℚ) (106025077164,106025077170) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (1620873/8388608:ℚ) (738635924475,738635924491) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (10962039/8388608:ℚ) (15281814688457,15281814688504) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw35,pw36,pw37,pw38]⟩

private def pw39 := cornerPower qLo qHi (25717733/33554432:ℚ) (6560086357173,6560086357195) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (7836699/33554432:ℚ) (997496029129,997496029147) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (551909/33554432:ℚ) (14880354093,14880354097) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (34106341/33554432:ℚ) (10261948646123,10261948646128) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw39,pw40,pw41,pw42]⟩

private def pw43 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.1)

private def pw44 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw44.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw45 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def pw46 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw47 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw48 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (HlawkaLower.criticalCornerPowers.2.2.2.2.2.1.2.2.2.2.1)

private def shift_00110 : Fin 3 → ℚ := ![(-1481429/4194304:ℚ), (-99045/524288:ℚ), (-7308125/8388608:ℚ)]

private def mixed_00110 : ℚ := (-2937927/2097152:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 2 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt3 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw46,pw47,pw48] (by decide +kernel) (gx:=gap3Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half true false

private def pw49 := cornerPower qLo qHi (11996369/16777216:ℚ) (5876495198650,5876495198674) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (586543/16777216:ℚ) (49161921796,49161921800) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (20384977/16777216:ℚ) (13616719797853,13616719797884) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw49,pw50,pw50,pw51]⟩

private def pw52 := cornerPower qLo qHi (13281407/16777216:ℚ) (6905015309952,6905015309972) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (698495/16777216:ℚ) (64843965786,64843965791) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (3495809/16777216:ℚ) (832468112159,832468112176) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (17475711/16777216:ℚ) (10667865815688,10667865815695) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw52,pw53,pw54,pw55]⟩

private def gap4Cap : ℚ := 4*(pw43.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw43 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw56 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw57 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def pw58 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw59 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.1)

private def shift_001110 : Fin 3 → ℚ := ![(2530857/4194304:ℚ), (-209473/4194304:ℚ), (-14189375/16777216:ℚ)]

private def mixed_001110 : ℚ := (906629/1048576:ℚ)

private def form_001110 : CornerBilinear := cornerBilinearOf 2 shift_001110 mixed_001110

private theorem check_001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001110) (cross:=mixed_001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001110) (ps:=profiles) box_001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt9 pt6 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw56,pw57,pw58,pw59] (by decide +kernel) (gx:=gap4Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_001111 : RayRectangle := box_00111.half true true

private def pw60 := cornerPower qLo qHi (8055285/8388608:ℚ) (9377572094244,9377572094251) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (333323/8388608:ℚ) (60220659849,60220659854) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw60,pw61,pw61,pw60]⟩

private def pw62 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def pw63 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.1)

private def shift_001111 : Fin 3 → ℚ := ![(-2309103/4194304:ℚ), (-732011/2097152:ℚ), (-3860981/4194304:ℚ)]

private def mixed_001111 : ℚ := (-3933331/1048576:ℚ)

private def form_001111 : CornerBilinear := cornerBilinearOf 2 shift_001111 mixed_001111

private theorem check_001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111) (cross:=mixed_001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111) (ps:=profiles) box_001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt8 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw44,pw47,pw63] (by decide +kernel) (gx:=gap4Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_00111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_split box_00111 true check_001110 check_001111

private theorem check_0011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 false check_000 check_001

private def box_01 : RayRectangle := box_0.half true true

private def box_010 : RayRectangle := box_01.half false false

private def box_0100 : RayRectangle := box_010.half true false

private def pw64 := cornerPower qLo qHi (15768337/33554432:ℚ) (3021268764713,3021268764741) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (34563311/33554432:ℚ) (10480723215709,10480723215715) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (32545553/33554432:ℚ) (9527658725647,9527658725653) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw64,pw65,pw64,pw66]⟩

private def pw67 := cornerPower qLo qHi (25517661/33554432:ℚ) (6479382962386,6479382962408) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (24813987/33554432:ℚ) (6198482344994,6198482345017) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (8740445/33554432:ℚ) (1185875228448,1185875228468) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw67,pw68,pw69,pw67]⟩

private def gap5Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw70 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.1)

private def shift_0100 : Fin 3 → ℚ := ![(-162477/1048576:ℚ), (2852047/8388608:ℚ), (-1619151/2097152:ℚ)]

private def mixed_0100 : ℚ := (-15225/1048576:ℚ)

private def form_0100 : CornerBilinear := cornerBilinearOf 2 shift_0100 mixed_0100

private theorem check_0100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100) (cross:=mixed_0100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100) (ps:=profiles) box_0100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt12 pt3 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw70,pw16,pw59] (by decide +kernel) (gx:=gap0Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_0101 : RayRectangle := box_010.half true true

private def pw71 := cornerPower qLo qHi (5412309/8388608:ℚ) (4993097414628,4993097414655) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (11364907/8388608:ℚ) (16181489376758,16181489376813) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw71,pw72,pw71,pw71]⟩

private def pw73 := cornerPower qLo qHi (30817253/33554432:ℚ) (8738284430610,8738284430621) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (36291611/33554432:ℚ) (11323431219376,11323431219388) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (14040037/33554432:ℚ) (2513502321879,2513502321906) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw73,pw74,pw75,pw75]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw76 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def pw77 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw78 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def pw79 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def shift_0101 : Fin 3 → ℚ := ![(-1942023/8388608:ℚ), (3670323/8388608:ℚ), (-3442871/4194304:ℚ)]

private def mixed_0101 : ℚ := (581307/4194304:ℚ)

private def form_0101 : CornerBilinear := cornerBilinearOf 2 shift_0101 mixed_0101

private theorem check_0101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101) (cross:=mixed_0101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101) (ps:=profiles) box_0101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt14 pt13 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw76,pw77,pw78,pw79] (by decide +kernel) (gx:=gap0Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 true check_0100 check_0101

private def box_011 : RayRectangle := box_01.half false true

private def box_0110 : RayRectangle := box_011.half true false

private def box_01100 : RayRectangle := box_0110.half false false

private def box_011000 : RayRectangle := box_01100.half true false

private def pw80 := cornerPower qLo qHi (11282755/16777216:ℚ) (5332163420751,5332163420777) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (9688765/16777216:ℚ) (4188546642523,4188546642551) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (2894147/16777216:ℚ) (617103079040,617103079055) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (15477059/16777216:ℚ) (8799873985685,8799873985695) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw80,pw81,pw82,pw83]⟩

private def pw84 := cornerPower qLo qHi (28087235/33554432:ℚ) (7543555052610,7543555052627) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (13855805/33554432:ℚ) (2461428188032,2461428188059) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (2921411/33554432:ℚ) (208780793252,208780793261) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw84,pw85,pw86,pw84]⟩

private def gap7Cap : ℚ := 4*(pw43.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw43 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw87 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw88 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.1)

private def shift_011000 : Fin 3 → ℚ := ![(-1481429/4194304:ℚ), (989405/2097152:ℚ), (-7308125/8388608:ℚ)]

private def mixed_011000 : ℚ := (19251/131072:ℚ)

private def form_011000 : CornerBilinear := cornerBilinearOf 2 shift_011000 mixed_011000

private theorem check_011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011000) (cross:=mixed_011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011000) (ps:=profiles) box_011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt16 pt8 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw87,pw33,pw57,pw88] (by decide +kernel) (gx:=gap3Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_011001 : RayRectangle := box_01100.half true true

private def pw89 := cornerPower qLo qHi (30530889/33554432:ℚ) (8609937291662,8609937291674) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (19800759/33554432:ℚ) (4334467238767,4334467238795) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (5365065/33554432:ℚ) (547132652273,547132652286) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (22142281/33554432:ℚ) (5174526659630,5174526659656) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw89,pw90,pw91,pw92]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw44.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw93 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw94 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_011001 : Fin 3 → ℚ := ![(-917959/2097152:ℚ), (2259147/4194304:ℚ), (-14896587/16777216:ℚ)]

private def mixed_011001 : ℚ := (508497/1048576:ℚ)

private def form_011001 : CornerBilinear := cornerBilinearOf 2 shift_011001 mixed_011001

private theorem check_011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011001) (cross:=mixed_011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011001) (ps:=profiles) box_011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt13 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw76,pw93,pw94,pw76] (by decide +kernel) (gx:=gap3Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_01100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_split box_01100 true check_011000 check_011001

private def box_01101 : RayRectangle := box_0110.half false true

private def box_011010 : RayRectangle := box_01101.half true false

private def box_0110100 : RayRectangle := box_011010.half false false

private def pw95 := cornerPower qLo qHi (914313/1048576:ℚ) (8047977935246,8047977935260) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (134263/1048576:ℚ) (384763105019,384763105030) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (3191/1048576:ℚ) (1026047567,1026047570) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (1045385/1048576:ℚ) (9951809770554,9951809770558) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw43,pw3,![pw95,pw96,pw97,pw98]⟩

private def pw99 := cornerPower qLo qHi (1930253/2097152:ℚ) (8768322384458,8768322384469) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (691187/2097152:ℚ) (1721843338867,1721843338890) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (95245/2097152:ℚ) (74427222632,74427222637) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (1668109/2097152:ℚ) (6957384998347,6957384998367) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw43,pw15,![pw99,pw100,pw101,pw102]⟩

private def pw103 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw104 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap9Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw104.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw104 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw105 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (HlawkaLower.criticalCornerPowers.2.1.2.1)

private def shift_0110100 : Fin 3 → ℚ := ![(-1443131/2097152:ℚ), (1655871/2097152:ℚ), (-16021083/16777216:ℚ)]

private def mixed_0110100 : ℚ := (371735/262144:ℚ)

private def form_0110100 : CornerBilinear := cornerBilinearOf 2 shift_0110100 mixed_0110100

private theorem check_0110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110100) (cross:=mixed_0110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110100) (ps:=profiles) box_0110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt17 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw76,pw32,pw105,pw70] (by decide +kernel) (gx:=gap9Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_0110101 : RayRectangle := box_011010.half false true

private def box_01101010 : RayRectangle := box_0110101.half true false

private def box_011010100 : RayRectangle := box_01101010.half false false

private def pw106 := cornerPower qLo qHi (14952487/16777216:ℚ) (8331853637279,8331853637292) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (3921881/16777216:ℚ) (998921310668,998921310686) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (272423/16777216:ℚ) (14579661679,14579661683) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw43,pw43,![pw106,pw107,pw108,pw106]⟩

private def pw109 := cornerPower qLo qHi (3851313/4194304:ℚ) (8735251497356,8735251497367) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (342991/4194304:ℚ) (189037491329,189037491337) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (80847/4194304:ℚ) (19133554521,19133554525) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (4113457/4194304:ℚ) (9696218701304,9696218701309) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw103,pw3,![pw109,pw110,pw111,pw112]⟩

private def pw113 := cornerPower qLo qHi (31566291/33554432:ℚ) (9077301329999,9077301330008) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (6182445/33554432:ℚ) (685019576383,685019576399) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (109011/33554432:ℚ) (1138073191,1138073194) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (29469139/33554432:ℚ) (8140216206103,8140216206117) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw103,pw43,![pw113,pw114,pw115,pw116]⟩

private def pw117 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def pw118 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.1)

private def gap10Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw118.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw118 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap11Cap : ℚ := 4*(pw103.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw103 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw119 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.1)

private def shift_011010100 : Fin 3 → ℚ := ![(-62989/131072:ℚ), (154067/262144:ℚ), (-974111/1048576:ℚ)]

private def mixed_011010100 : ℚ := (-108829/131072:ℚ)

private def form_011010100 : CornerBilinear := cornerBilinearOf 2 shift_011010100 mixed_011010100

private theorem check_011010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010100) (cross:=mixed_011010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010100) (ps:=profiles) box_011010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt21 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw44,pw119,pw79] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_011010101 : RayRectangle := box_01101010.half false true

private def box_0110101010 : RayRectangle := box_011010101.half true false

private def pw120 := cornerPower qLo qHi (31396677/33554432:ℚ) (9000116791744,9000116791753) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (4254907/33554432:ℚ) (378887971216,378887971227) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (60603/33554432:ℚ) (448789281,448789284) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw103,pw103,![pw120,pw121,pw122,pw120]⟩

private def pw123 := cornerPower qLo qHi (16491829/16777216:ℚ) (9731736221826,9731736221831) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (1333963/16777216:ℚ) (180806107073,180806107081) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (285387/16777216:ℚ) (15694536591,15694536595) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (15443253/16777216:ℚ) (8769428481599,8769428481609) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw3,pw103,![pw123,pw124,pw125,pw126]⟩

private def gap12Cap : ℚ := 4*(pw117.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw117 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap13Cap : ℚ := 4*(pw117.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw117 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw127 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def shift_0110101010 : Fin 3 → ℚ := ![(-90515/262144:ℚ), (143029/524288:ℚ), (-3860981/4194304:ℚ)]

private def mixed_0110101010 : ℚ := (-176345/65536:ℚ)

private def form_0110101010 : CornerBilinear := cornerBilinearOf 2 shift_0110101010 mixed_0110101010

private theorem check_0110101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101010) (cross:=mixed_0110101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101010) (ps:=profiles) box_0110101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt24 pt11 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw127,pw118,pw79] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_0110101011 : RayRectangle := box_011010101.half true true

private def box_01101010110 : RayRectangle := box_0110101011.half false false

private def pw128 := cornerPower qLo qHi (32238541/33554432:ℚ) (9385600166939,9385600166946) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (3413043/33554432:ℚ) (267148864940,267148864950) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (267315/33554432:ℚ) (4716253052,4716253056) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (31189965/33554432:ℚ) (8906379745366,8906379745376) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw117,pw103,![pw128,pw129,pw130,pw131]⟩

private def pw132 := cornerPower qLo qHi (32506549/33554432:ℚ) (9509567399844,9509567399850) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (5242187/33554432:ℚ) (527404683408,527404683421) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (693/33554432:ℚ) (375338,375341) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (29360821/33554432:ℚ) (8092844313430,8092844313444) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw117,pw43,![pw132,pw133,pw134,pw135]⟩

private def pw136 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.1)

private def gap14Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw119.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw119 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap15Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw118.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw118 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010110 : Fin 3 → ℚ := ![(-109591/262144:ℚ), (341087/524288:ℚ), (-15936787/16777216:ℚ)]

private def mixed_01101010110 : ℚ := (-49197/16384:ℚ)

private def form_01101010110 : CornerBilinear := cornerBilinearOf 2 shift_01101010110 mixed_01101010110

private theorem check_01101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010110) (cross:=mixed_01101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010110) (ps:=profiles) box_01101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt23 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw57,pw119,pw76] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_01101010111 : RayRectangle := box_0110101011.half false true

private def box_011010101110 : RayRectangle := box_01101010111.half false false

private def pw137 := cornerPower qLo qHi (16310943/16777216:ℚ) (9563101163264,9563101163270) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (1514849/16777216:ℚ) (221178820874,221178820883) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (204129/16777216:ℚ) (9227620629,9227620633) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (15524511/16777216:ℚ) (8842674662423,8842674662433) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw136,pw103,![pw137,pw138,pw139,pw140]⟩

private def pw141 := cornerPower qLo qHi (16500107/16777216:ℚ) (9739479585717,9739479585722) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (2374261/16777216:ℚ) (450882538108,450882538120) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (14965/16777216:ℚ) (146699936,146699939) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (14665099/16777216:ℚ) (8079470132524,8079470132539) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw136,pw43,![pw141,pw142,pw143,pw144]⟩

private def pw145 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.1)

private def pw146 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.1)

private def gap16Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw146.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw146 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011010101110 : Fin 3 → ℚ := ![(-10881/262144:ℚ), (69991/131072:ℚ), (-15739367/16777216:ℚ)]

private def mixed_011010101110 : ℚ := (-6895/1024:ℚ)

private def form_011010101110 : CornerBilinear := cornerBilinearOf 2 shift_011010101110 mixed_011010101110

private theorem check_011010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010101110) (cross:=mixed_011010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010101110) (ps:=profiles) box_011010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt27 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw127,pw119,pw76] (by decide +kernel) (gx:=gap16Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_011010101111 : RayRectangle := box_01101010111.half false true

private theorem check_011010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101111 :=
  adaptiveCornerCheck_omitted (r:=box_011010101111) (main:=2) ![⟨(4572473707,4572473710),
    (877914951986,877914952028),
    (0,0)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8672578755516,8672578755527),
    (9248618931175,9248618931191),
    (9723070854223,9723070854231)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010111 :=
  adaptiveCornerCheck_split box_01101010111 false check_011010101110 check_011010101111

private theorem check_0110101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101011 :=
  adaptiveCornerCheck_split box_0110101011 false check_01101010110 check_01101010111

private theorem check_011010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101 :=
  adaptiveCornerCheck_split box_011010101 true check_0110101010 check_0110101011

private theorem check_01101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010 :=
  adaptiveCornerCheck_split box_01101010 false check_011010100 check_011010101

private def box_01101011 : RayRectangle := box_0110101.half true true

private def box_011010110 : RayRectangle := box_01101011.half false false

private def pw147 := cornerPower qLo qHi (16183685/16777216:ℚ) (9445115150748,9445115150755) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (4787835/16777216:ℚ) (1370439851047,1370439851068) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (455045/16777216:ℚ) (32877126549,32877126554) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (13037957/16777216:ℚ) (6705485061674,6705485061695) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw103,pw15,![pw147,pw148,pw149,pw150]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw104.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw104 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw151 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_011010110 : Fin 3 → ℚ := ![(-49421/65536:ℚ), (368517/524288:ℚ), (-3956827/4194304:ℚ)]

private def mixed_011010110 : ℚ := (177995/131072:ℚ)

private def form_011010110 : CornerBilinear := cornerBilinearOf 2 shift_011010110 mixed_011010110

private theorem check_011010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010110) (cross:=mixed_011010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010110) (ps:=profiles) box_011010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt20 pt23 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw58,pw118,pw151] (by decide +kernel) (gx:=gap10Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_011010111 : RayRectangle := box_01101011.half false true

private theorem check_011010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010111 :=
  adaptiveCornerCheck_omitted (r:=box_011010111) (main:=2) ![⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101011 :=
  adaptiveCornerCheck_split box_01101011 false check_011010110 check_011010111

private theorem check_0110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101 :=
  adaptiveCornerCheck_split box_0110101 true check_01101010 check_01101011

private theorem check_011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010 :=
  adaptiveCornerCheck_split box_011010 false check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half true true

private def box_0110110 : RayRectangle := box_011011.half false false

private def box_01101100 : RayRectangle := box_0110110.half true false

private def pw152 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw153 := cornerPower qLo qHi (29292163/33554432:ℚ) (8062870230887,8062870230901) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (16845181/33554432:ℚ) (3354761111603,3354761111630) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (4126339/33554432:ℚ) (360903361318,360903361329) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (25097859/33554432:ℚ) (6311248507551,6311248507573) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw15,pw152,![pw153,pw154,pw155,pw156]⟩

private def pw157 := cornerPower qLo qHi (7997889/8388608:ℚ) (9271889562930,9271889562937) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (3536447/8388608:ℚ) (2543574800069,2543574800095) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (657857/8388608:ℚ) (176901450348,176901450356) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (5900737/8388608:ℚ) (5725898650884,5725898650908) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw43,pw152,![pw157,pw158,pw159,pw160]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw44.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw161 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_01101100 : Fin 3 → ℚ := ![(-894501/2097152:ℚ), (135883/262144:ℚ), (-14883469/16777216:ℚ)]

private def mixed_01101100 : ℚ := (24355/65536:ℚ)

private def form_01101100 : CornerBilinear := cornerBilinearOf 2 shift_01101100 mixed_01101100

private theorem check_01101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101100) (cross:=mixed_01101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101100) (ps:=profiles) box_01101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt31 pt20 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw161,pw104,pw87] (by decide +kernel) (gx:=gap9Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_01101101 : RayRectangle := box_0110110.half true true

private theorem check_01101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101101 :=
  adaptiveCornerCheck_omitted (r:=box_01101101) (main:=2) ![⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110110 :=
  adaptiveCornerCheck_split box_0110110 true check_01101100 check_01101101

private def box_0110111 : RayRectangle := box_011011.half false true

private theorem check_0110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110111 :=
  adaptiveCornerCheck_omitted (r:=box_0110111) (main:=2) ![⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011011 :=
  adaptiveCornerCheck_split box_011011 false check_0110110 check_0110111

private theorem check_01101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_split box_01101 true check_011010 check_011011

private theorem check_0110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 false check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half true true

private def box_01110 : RayRectangle := box_0111.half false false

private def box_011100 : RayRectangle := box_01110.half true false

private def pw162 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw163 := cornerPower qLo qHi (28158753/33554432:ℚ) (7574021697515,7574021697532) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (30561503/33554432:ℚ) (8623624880153,8623624880165) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (11381537/33554432:ℚ) (1802114907035,1802114907059) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (19770145/33554432:ℚ) (4323850369265,4323850369292) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw7,pw162,![pw163,pw164,pw165,pw166]⟩

private def pw167 := cornerPower qLo qHi (33069889/33554432:ℚ) (9772092003206,9772092003210) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (25650367/33554432:ℚ) (6532871651070,6532871651092) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (7904065/33554432:ℚ) (1011120731305,1011120731323) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (16292673/33554432:ℚ) (3182043030047,3182043030074) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw15,pw162,![pw167,pw168,pw169,pw170]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011100 : Fin 3 → ℚ := ![(-255777/1048576:ℚ), (439349/1048576:ℚ), (-13893085/16777216:ℚ)]

private def mixed_011100 : ℚ := (25523/262144:ℚ)

private def form_011100 : CornerBilinear := cornerBilinearOf 2 shift_011100 mixed_011100

private theorem check_011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011100) (cross:=mixed_011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011100) (ps:=profiles) box_011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt33 pt18 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw76,pw58,pw45] (by decide +kernel) (gx:=gap3Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_011101 : RayRectangle := box_01110.half true true

private theorem check_011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011101 :=
  adaptiveCornerCheck_omitted (r:=box_011101) (main:=2) ![⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3333333333331,3333333333358),
    (4444444444440,4444444444509),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_split box_01110 true check_011100 check_011101

private def box_01111 : RayRectangle := box_0111.half false true

private theorem check_01111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01111 :=
  adaptiveCornerCheck_omitted (r:=box_01111) (main:=2) ![⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (0,0)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (0,0),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_split box_0111 false check_01110 check_01111

private theorem check_011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 true check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 false check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 true check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def box_10 : RayRectangle := box_1.half true false

private def box_100 : RayRectangle := box_10.half false false

private def box_1000 : RayRectangle := box_100.half true false

private def box_10000 : RayRectangle := box_1000.half false false

private def pw171 := cornerPower qLo qHi (18449213/33554432:ℚ) (3874994114879,3874994114906) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (23493827/33554432:ℚ) (5683998391656,5683998391681) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (43615037/33554432:ℚ) (15153243423949,15153243423995) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw171,pw171,pw172,pw173]⟩

private def pw174 := cornerPower qLo qHi (26207423/33554432:ℚ) (6759164112196,6759164112216) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (9430207/33554432:ℚ) (1337590684728,1337590684749) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (15735617/33554432:ℚ) (3011338244035,3011338244062) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (34596031/33554432:ℚ) (10496453204587,10496453204594) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw174,pw175,pw176,pw177]⟩

private def pw178 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def pw179 := cornerPower (2-qHi) (2-qLo) (16/23:ℚ) (8601750288023,8601750288059) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.1)

private def shift_10000 : Fin 3 → ℚ := ![(-120659/4194304:ℚ), (896975/8388608:ℚ), (-6436727/8388608:ℚ)]

private def mixed_10000 : ℚ := (-266577/2097152:ℚ)

private def form_10000 : CornerBilinear := cornerBilinearOf 2 shift_10000 mixed_10000

private theorem check_10000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10000) (cross:=mixed_10000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10000) (ps:=profiles) box_10000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw178,pw18,pw179] (by decide +kernel) (gx:=gap7Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_10001 : RayRectangle := box_1000.half false true

private def pw180 := cornerPower qLo qHi (22262535/33554432:ℚ) (5219139059626,5219139059652) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (28069113/33554432:ℚ) (7535842285408,7535842285426) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (39039751/33554432:ℚ) (12712255493348,12712255493371) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw180,pw180,pw181,pw182]⟩

private def pw183 := cornerPower qLo qHi (29937637/33554432:ℚ) (8346281830850,8346281830864) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (13160421/33554432:ℚ) (2268528656959,2268528656985) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (20394011/33554432:ℚ) (4542095172433,4542095172460) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw183,pw184,pw185,pw183]⟩

private def shift_10001 : Fin 3 → ℚ := ![(273599/2097152:ℚ), (273645/4194304:ℚ), (-13541311/16777216:ℚ)]

private def mixed_10001 : ℚ := (20777/524288:ℚ)

private def form_10001 : CornerBilinear := cornerBilinearOf 2 shift_10001 mixed_10001

private theorem check_10001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10001) (cross:=mixed_10001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10001) (ps:=profiles) box_10001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt36 pt37 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw151,pw31,pw87,pw59] (by decide +kernel) (gx:=gap8Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private theorem check_1000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_split box_1000 false check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def box_100100 : RayRectangle := box_10010.half true false

private def pw186 := cornerPower qLo qHi (30190531/33554432:ℚ) (8458303872346,8458303872358) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (5024707/33554432:ℚ) (493148676318,493148676331) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (11752509/33554432:ℚ) (1896096760492,1896096760516) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw186,pw187,pw188,pw186]⟩

private def pw189 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.1)

private def shift_100100 : Fin 3 → ℚ := ![(123407/524288:ℚ), (-209473/4194304:ℚ), (-14189375/16777216:ℚ)]

private def mixed_100100 : ℚ := (420669/1048576:ℚ)

private def form_100100 : CornerBilinear := cornerBilinearOf 2 shift_100100 mixed_100100

private theorem check_100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100100) (cross:=mixed_100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100100) (ps:=profiles) box_100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt10 pt36 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw151,pw94,pw16,pw189] (by decide +kernel) (gx:=gap7Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_100101 : RayRectangle := box_10010.half true true

private def box_1001010 : RayRectangle := box_100101.half false false

private def box_10010100 : RayRectangle := box_1001010.half true false

private def pw190 := cornerPower qLo qHi (14690329/16777216:ℚ) (8101512211169,8101512211184) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (10265/16777216:ℚ) (80712983,80712986) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (2086887/16777216:ℚ) (367501164829,367501164840) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (16787481/16777216:ℚ) (10009699196404,10009699196407) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw3,pw43,![pw190,pw191,pw192,pw193]⟩

private def pw194 := cornerPower qLo qHi (7113097/8388608:ℚ) (7699584384281,7699584384298) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (821641/8388608:ℚ) (251628875946,251628875955) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (2324087/8388608:ℚ) (1307622654588,1307622654609) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (8161673/8388608:ℚ) (9574629376044,9574629376050) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw43,pw15,![pw194,pw195,pw196,pw197]⟩

private def pw198 := cornerPower qLo qHi (15376871/16777216:ℚ) (8709758602477,8709758602488) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (696807/16777216:ℚ) (64595772218,64595772223) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (3497497/16777216:ℚ) (833105307616,833105307633) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw43,pw43,![pw198,pw199,pw200,pw198]⟩

private def pw201 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def shift_10010100 : Fin 3 → ℚ := ![(620279/1048576:ℚ), (-180173/524288:ℚ), (-7710643/8388608:ℚ)]

private def mixed_10010100 : ℚ := (258245/131072:ℚ)

private def form_10010100 : CornerBilinear := cornerBilinearOf 2 shift_10010100 mixed_10010100

private theorem check_10010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010100) (cross:=mixed_10010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010100) (ps:=profiles) box_10010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt40 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw76,pw104,pw94,pw201] (by decide +kernel) (gx:=gap11Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_10010101 : RayRectangle := box_1001010.half true true

private def box_100101010 : RayRectangle := box_10010101.half false false

private def box_1001010100 : RayRectangle := box_100101010.half true false

private def pw202 := cornerPower qLo qHi (15487465/16777216:ℚ) (8809253410697,8809253410707) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (241175/16777216:ℚ) (12019453685,12019453688) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (1289751/16777216:ℚ) (171400686206,171400686214) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (16536041/16777216:ℚ) (9773119122427,9773119122431) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw3,pw103,![pw202,pw203,pw204,pw205]⟩

private def pw206 := cornerPower qLo qHi (1877353/2097152:ℚ) (8390516850493,8390516850506) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (42345/2097152:ℚ) (20594987684,20594987688) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (350871/2097152:ℚ) (587901352267,587901352281) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (2008425/2097152:ℚ) (9337776049176,9337776049183) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw103,pw43,![pw206,pw207,pw208,pw209]⟩

private def pw210 := cornerPower qLo qHi (15756919/16777216:ℚ) (9053406092612,9053406092621) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (28279/16777216:ℚ) (402247612,402247615) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (2068873/16777216:ℚ) (362485947343,362485947354) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw103,pw103,![pw210,pw211,pw212,pw210]⟩

private def shift_1001010100 : Fin 3 → ℚ := ![(313875/524288:ℚ), (-17053/32768:ℚ), (-7895993/8388608:ℚ)]

private def mixed_1001010100 : ℚ := (59041/32768:ℚ)

private def form_1001010100 : CornerBilinear := cornerBilinearOf 2 shift_1001010100 mixed_1001010100

private theorem check_1001010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010100) (cross:=mixed_1001010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010100) (ps:=profiles) box_1001010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt43 pt44 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw119,pw57,pw70] (by decide +kernel) (gx:=gap13Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_1001010101 : RayRectangle := box_100101010.half true true

private def box_10010101010 : RayRectangle := box_1001010101.half false false

private def pw213 := cornerPower qLo qHi (15699125/16777216:ℚ) (9000831483114,9000831483123) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (29515/16777216:ℚ) (430467215,430467218) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (1602379/16777216:ℚ) (241774294844,241774294853) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (16223413/16777216:ℚ) (9481890527848,9481890527855) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw117,pw103,![pw213,pw214,pw215,pw216]⟩

private def pw217 := cornerPower qLo qHi (32728969/33554432:ℚ) (9612903047677,9612903047682) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (825463/33554432:ℚ) (28165176319,28165176323) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (1874039/33554432:ℚ) (103296956855,103296956861) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (31680393/33554432:ℚ) (9129361324846,9129361324854) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw117,pw3,![pw217,pw218,pw219,pw220]⟩

private def gap20Cap : ℚ := 4*(pw136.cert.values.hi)

private theorem gap20 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_uniform pw136 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101010 : Fin 3 → ℚ := ![(16459/524288:ℚ), (-98817/524288:ℚ), (-3860981/4194304:ℚ)]

private def mixed_10010101010 : ℚ := (-84509/32768:ℚ)

private def form_10010101010 : CornerBilinear := cornerBilinearOf 2 shift_10010101010 mixed_10010101010

private theorem check_10010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010) (cross:=mixed_10010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010) (ps:=profiles) box_10010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt11 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw118,pw104,pw79] (by decide +kernel) (gx:=gap20Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_10010101011 : RayRectangle := box_1001010101.half false true

private def pw221 := cornerPower qLo qHi (33146127/33554432:ℚ) (9807822408126,9807822408130) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (408305/33554432:ℚ) (9229304414,9229304417) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (2505457/33554432:ℚ) (163668272960,163668272967) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (31048975/33554432:ℚ) (8842653446966,8842653446976) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw103,pw3,![pw221,pw222,pw223,pw224]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw119.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw119 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101011 : Fin 3 → ℚ := ![(53565/262144:ℚ), (19427/1048576:ℚ), (-15534595/16777216:ℚ)]

private def mixed_10010101011 : ℚ := (-150785/16384:ℚ)

private def form_10010101011 : CornerBilinear := cornerBilinearOf 2 shift_10010101011 mixed_10010101011

private theorem check_10010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101011) (cross:=mixed_10010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101011) (ps:=profiles) box_10010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt47 pt45 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw119,pw104,pw62] (by decide +kernel) (gx:=gap21Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_1001010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101 :=
  adaptiveCornerCheck_split box_1001010101 false check_10010101010 check_10010101011

private theorem check_100101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010 :=
  adaptiveCornerCheck_split box_100101010 true check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half false true

private def box_1001010110 : RayRectangle := box_100101011.half true false

private def pw225 := cornerPower qLo qHi (16021549/16777216:ℚ) (9295576979577,9295576979584) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (292909/16777216:ℚ) (16355214459,16355214463) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (2852819/16777216:ℚ) (603194613385,603194613400) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (14972973/16777216:ℚ) (8349953626725,8349953626738) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw43,pw103,![pw225,pw226,pw227,pw228]⟩

private def shift_1001010110 : Fin 3 → ℚ := ![(353075/524288:ℚ), (-38403/65536:ℚ), (-7935193/8388608:ℚ)]

private def mixed_1001010110 : ℚ := (93417/32768:ℚ)

private def form_1001010110 : CornerBilinear := cornerBilinearOf 2 shift_1001010110 mixed_1001010110

private theorem check_1001010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010110) (cross:=mixed_1001010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010110) (ps:=profiles) box_1001010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt45 pt42 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw118,pw47,pw62] (by decide +kernel) (gx:=gap15Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_1001010111 : RayRectangle := box_100101011.half true true

private def box_10010101110 : RayRectangle := box_1001010111.half true false

private def pw229 := cornerPower qLo qHi (32424671/33554432:ℚ) (9471631015616,9471631015623) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (81185/33554432:ℚ) (713351641,713351644) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (3226913/33554432:ℚ) (244428790618,244428790627) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (31376095/33554432:ℚ) (8990767305642,8990767305651) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw103,pw117,![pw229,pw230,pw231,pw232]⟩

private def pw233 := cornerPower qLo qHi (16379107/16777216:ℚ) (9626520828103,9626520828109) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (126179/16777216:ℚ) (4304900589,4304900592) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (2495261/16777216:ℚ) (487841593788,487841593801) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (14806243/16777216:ℚ) (8203064445798,8203064445812) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw43,pw117,![pw233,pw234,pw235,pw236]⟩

private def shift_10010101110 : Fin 3 → ℚ := ![(455375/524288:ℚ), (-291131/262144:ℚ), (-8210231/8388608:ℚ)]

private def mixed_10010101110 : ℚ := (195717/32768:ℚ)

private def form_10010101110 : CornerBilinear := cornerBilinearOf 2 shift_10010101110 mixed_10010101110

private theorem check_10010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101110) (cross:=mixed_10010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101110) (ps:=profiles) box_10010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt50 pt49 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw119,pw57,pw62] (by decide +kernel) (gx:=gap15Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_10010101111 : RayRectangle := box_1001010111.half true true

private def box_100101011110 : RayRectangle := box_10010101111.half true false

private def pw237 := cornerPower qLo qHi (32805809/33554432:ℚ) (9648698397124,9648698397129) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (224335/33554432:ℚ) (3572233009,3572233012) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (2845775/33554432:ℚ) (200278574410,200278574418) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (31232945/33554432:ℚ) (8925839918226,8925839918235) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw103,pw136,![pw237,pw238,pw239,pw240]⟩

private def pw241 := cornerPower qLo qHi (16573835/16777216:ℚ) (9808546061571,9808546061575) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (58763/16777216:ℚ) (1282155867,1282155870) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (2300533/16777216:ℚ) (428893479374,428893479386) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (14738827/16777216:ℚ) (8143944488809,8143944488823) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw43,pw136,![pw241,pw242,pw243,pw244]⟩

private def shift_100101011110 : Fin 3 → ℚ := ![(698397/1048576:ℚ), (-27669/65536:ℚ), (-501861/524288:ℚ)]

private def mixed_100101011110 : ℚ := (-4159/8192:ℚ)

private def form_100101011110 : CornerBilinear := cornerBilinearOf 2 shift_100101011110 mixed_100101011110

private theorem check_100101011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101011110) (cross:=mixed_100101011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101011110) (ps:=profiles) box_100101011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt52 pt51 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw119,pw127,pw76] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_100101011111 : RayRectangle := box_10010101111.half true true

private def box_1001010111110 : RayRectangle := box_100101011111.half false false

private def pw245 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (HlawkaLower.criticalCornerPowers.2.2.2.1.1)

private def pw246 := cornerPower qLo qHi (8255033/8388608:ℚ) (9748798393835,9748798393839) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (2503/8388608:ℚ) (25860929,25860932) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (920007/8388608:ℚ) (301020759656,301020759666) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (7599673/8388608:ℚ) (8550923917316,8550923917328) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw245,pw136,![pw246,pw247,pw248,pw249]⟩

private def pw250 := cornerPower qLo qHi (33449243/33554432:ℚ) (9950358960265,9950358960268) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (105189/33554432:ℚ) (1075482328,1075482331) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (3250917/33554432:ℚ) (247316879816,247316879826) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (30303515/33554432:ℚ) (8508529263825,8508529263838) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw245,pw3,![pw250,pw251,pw252,pw253]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (3/32:ℚ) pw118.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw118 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap23Cap : ℚ := 4*(pw145.cert.values.hi)

private theorem gap23 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_uniform pw145 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010111110 : Fin 3 → ℚ := ![(55293/131072:ℚ), (24853/65536:ℚ), (-15762679/16777216:ℚ)]

private def mixed_1001010111110 : ℚ := (-88793/8192:ℚ)

private def form_1001010111110 : CornerBilinear := cornerBilinearOf 2 shift_1001010111110 mixed_1001010111110

private theorem check_1001010111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010111110) (cross:=mixed_1001010111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010111110) (ps:=profiles) box_1001010111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt48 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw119,pw104,pw76] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_1001010111111 : RayRectangle := box_100101011111.half false true

private theorem check_1001010111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111111 :=
  adaptiveCornerCheck_omitted (r:=box_1001010111111) (main:=2) ![⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(4572473707,4572473710),
    (877914951986,877914952028),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8438786884725,8438786884738),
    (9248618931175,9248618931191),
    (9535302314482,9535302314493)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100101011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011111 :=
  adaptiveCornerCheck_split box_100101011111 false check_1001010111110 check_1001010111111

private theorem check_10010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101111 :=
  adaptiveCornerCheck_split box_10010101111 true check_100101011110 check_100101011111

private theorem check_1001010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111 :=
  adaptiveCornerCheck_split box_1001010111 true check_10010101110 check_10010101111

private theorem check_100101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011 :=
  adaptiveCornerCheck_split box_100101011 true check_1001010110 check_1001010111

private theorem check_10010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101 :=
  adaptiveCornerCheck_split box_10010101 false check_100101010 check_100101011

private theorem check_1001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010 :=
  adaptiveCornerCheck_split box_1001010 true check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half false true

private def box_10010110 : RayRectangle := box_1001011.half true false

private def pw254 := cornerPower qLo qHi (16175867/16777216:ℚ) (9437884404393,9437884404400) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (1495803/16777216:ℚ) (216787510058,216787510066) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (4795653/16777216:ℚ) (1373988334459,1373988334481) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (14078715/16777216:ℚ) (7573457688567,7573457688584) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw15,pw43,![pw254,pw255,pw256,pw257]⟩

private def pw258 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_10010110 : Fin 3 → ℚ := ![(639311/2097152:ℚ), (-344353/2097152:ℚ), (-14820039/16777216:ℚ)]

private def mixed_10010110 : ℚ := (140151/262144:ℚ)

private def form_10010110 : CornerBilinear := cornerBilinearOf 2 shift_10010110 mixed_10010110

private theorem check_10010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010110) (cross:=mixed_10010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010110) (ps:=profiles) box_10010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt42 pt39 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw127,pw258,pw79] (by decide +kernel) (gx:=gap17Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_10010111 : RayRectangle := box_1001011.half true true

private def box_100101110 : RayRectangle := box_10010111.half true false

private def box_1001011100 : RayRectangle := box_100101110.half false false

private def pw259 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw260 := cornerPower qLo qHi (31533933/33554432:ℚ) (9062557727545,9062557727554) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (2173805/33554432:ℚ) (130684961845,130684961852) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (8311955/33554432:ℚ) (1095061962284,1095061962303) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (29436781/33554432:ℚ) (8126054041548,8126054041562) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw259,pw43,![pw260,pw261,pw262,pw263]⟩

private def pw264 := cornerPower qLo qHi (32737313/33554432:ℚ) (9616787661986,9616787661991) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (1280033/33554432:ℚ) (56452757965,56452757970) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (7108575/33554432:ℚ) (854647519800,854647519817) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (28543009/33554432:ℚ) (7738488952981,7738488952998) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw259,pw103,![pw264,pw265,pw266,pw267]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw104.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw104 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001011100 : Fin 3 → ℚ := ![(440337/1048576:ℚ), (-103183/262144:ℚ), (-1917345/2097152:ℚ)]

private def mixed_1001011100 : ℚ := (10747/8192:ℚ)

private def form_1001011100 : CornerBilinear := cornerBilinearOf 2 shift_1001011100 mixed_1001011100

private theorem check_1001011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001011100) (cross:=mixed_1001011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001011100) (ps:=profiles) box_1001011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt49 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw105,pw44,pw76] (by decide +kernel) (gx:=gap24Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_1001011101 : RayRectangle := box_100101110.half false true

private theorem check_1001011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011101 :=
  adaptiveCornerCheck_omitted (r:=box_1001011101) (main:=2) ![⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101110 :=
  adaptiveCornerCheck_split box_100101110 false check_1001011100 check_1001011101

private def box_100101111 : RayRectangle := box_10010111.half true true

private theorem check_100101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101111 :=
  adaptiveCornerCheck_omitted (r:=box_100101111) (main:=2) ![⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111 :=
  adaptiveCornerCheck_split box_10010111 true check_100101110 check_100101111

private theorem check_1001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011 :=
  adaptiveCornerCheck_split box_1001011 true check_10010110 check_10010111

private theorem check_100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101 :=
  adaptiveCornerCheck_split box_100101 false check_1001010 check_1001011

private theorem check_10010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010 :=
  adaptiveCornerCheck_split box_10010 true check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half false true

private def box_100110 : RayRectangle := box_10011.half true false

private def box_1001100 : RayRectangle := box_100110.half false false

private def pw268 := cornerPower qLo qHi (14034349/16777216:ℚ) (7535665694507,7535665694525) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (5645741/16777216:ℚ) (1779567268581,1779567268604) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (9034323/16777216:ℚ) (3749070379228,3749070379256) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (16131501/16777216:ℚ) (9396889706431,9396889706438) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw152,pw7,![pw268,pw269,pw270,pw271]⟩

private def pw272 := cornerPower qLo qHi (31974289/33554432:ℚ) (9263959069722,9263959069730) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (6808465/33554432:ℚ) (798169988734,798169988750) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (14163055/33554432:ℚ) (2548497555334,2548497555360) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (27779985/33554432:ℚ) (7413183123319,7413183123337) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw152,pw15,![pw272,pw273,pw274,pw275]⟩

private def shift_1001100 : Fin 3 → ℚ := ![(390911/2097152:ℚ), (28081/2097152:ℚ), (-13983941/16777216:ℚ)]

private def mixed_1001100 : ℚ := (77517/524288:ℚ)

private def form_1001100 : CornerBilinear := cornerBilinearOf 2 shift_1001100 mixed_1001100

private theorem check_1001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001100) (cross:=mixed_1001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001100) (ps:=profiles) box_1001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt39 pt59 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw58,pw178,pw70] (by decide +kernel) (gx:=gap18Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_1001101 : RayRectangle := box_100110.half false true

private def box_10011010 : RayRectangle := box_1001101.half true false

private def pw276 := cornerPower qLo qHi (29986147/33554432:ℚ) (8367727101061,8367727101074) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (9014627/33554432:ℚ) (1245374670801,1245374670821) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (16151197/33554432:ℚ) (3138360303053,3138360303081) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw152,pw152,![pw276,pw277,pw278,pw276]⟩

private def pw279 := cornerPower qLo qHi (31832191/33554432:ℚ) (9198790608553,9198790608561) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (10860671/33554432:ℚ) (1673160469321,1673160469345) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (18499457/33554432:ℚ) (3891733598755,3891733598783) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (27637887/33554432:ℚ) (7353172381891,7353172381910) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw7,pw152,![pw279,pw280,pw281,pw282]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw258.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw258 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap26Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw258.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw258 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10011010 : Fin 3 → ℚ := ![(319793/2097152:ℚ), (55509/1048576:ℚ), (-13629201/16777216:ℚ)]

private def mixed_10011010 : ℚ := (22895/262144:ℚ)

private def form_10011010 : CornerBilinear := cornerBilinearOf 2 shift_10011010 mixed_10011010

private theorem check_10011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011010) (cross:=mixed_10011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011010) (ps:=profiles) box_10011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt61 pt38 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw46,pw17,pw62] (by decide +kernel) (gx:=gap25Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_10011011 : RayRectangle := box_1001101.half true true

private def box_100110110 : RayRectangle := box_10011011.half false false

private def pw283 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw284 := cornerPower qLo qHi (30907655/33554432:ℚ) (8778947634378,8778947634388) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (9936135/33554432:ℚ) (1453101505732,1453101505754) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (17326841/33554432:ℚ) (3508063278429,3508063278457) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (28810503/33554432:ℚ) (7853748443802,7853748443818) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw283,pw152,![pw284,pw285,pw286,pw287]⟩

private def pw288 := cornerPower qLo qHi (4109659/4194304:ℚ) (9682032958545,9682032958550) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (963931/4194304:ℚ) (972345985285,972345985303) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (1919653/4194304:ℚ) (2897375676918,2897375676945) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (3323227/4194304:ℚ) (6914494803239,6914494803259) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw283,pw15,![pw288,pw289,pw290,pw291]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (7/16:ℚ) pw258.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw258 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap28Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw44.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100110110 : Fin 3 → ℚ := ![(182643/1048576:ℚ), (-535/524288:ℚ), (-13977759/16777216:ℚ)]

private def mixed_100110110 : ℚ := (18525/131072:ℚ)

private def form_100110110 : CornerBilinear := cornerBilinearOf 2 shift_100110110 mixed_100110110

private theorem check_100110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110110) (cross:=mixed_100110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110110) (ps:=profiles) box_100110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt60 pt63 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw19,pw161,pw151] (by decide +kernel) (gx:=gap27Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_100110111 : RayRectangle := box_10011011.half false true

private theorem check_100110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110111 :=
  adaptiveCornerCheck_omitted (r:=box_100110111) (main:=2) ![⟨(3009222285514,3009222285541),
    (6165745954114,6165745954171),
    (6666666666663,6666666666715)⟩,⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011011 :=
  adaptiveCornerCheck_split box_10011011 false check_100110110 check_100110111

private theorem check_1001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101 :=
  adaptiveCornerCheck_split box_1001101 true check_10011010 check_10011011

private theorem check_100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110 :=
  adaptiveCornerCheck_split box_100110 false check_1001100 check_1001101

private def box_100111 : RayRectangle := box_10011.half true true

private def box_1001110 : RayRectangle := box_100111.half true false

private def box_10011100 : RayRectangle := box_1001110.half false false

private def box_100111000 : RayRectangle := box_10011100.half true false

private def pw292 := cornerPower qLo qHi (31251911/33554432:ℚ) (8934432190201,8934432190211) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (3988935/33554432:ℚ) (342041959247,342041959258) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (10691129/33554432:ℚ) (1631952097617,1631952097640) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (29154759/33554432:ℚ) (8003007026901,8003007026916) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw15,pw259,![pw292,pw293,pw294,pw295]⟩

private def pw296 := cornerPower qLo qHi (33001137/33554432:ℚ) (9739911346548,9739911346552) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (5738161/33554432:ℚ) (608653269178,608653269193) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (13136207/33554432:ℚ) (2261916758376,2261916758402) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (26709681/33554432:ℚ) (6965624013346,6965624013366) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw152,pw259,![pw296,pw297,pw298,pw299]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-3/16:ℚ) pw57.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw57 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100111000 : Fin 3 → ℚ := ![(225761/1048576:ℚ), (-20467/262144:ℚ), (-14367575/16777216:ℚ)]

private def mixed_100111000 : ℚ := (8633/32768:ℚ)

private def form_100111000 : CornerBilinear := cornerBilinearOf 2 shift_100111000 mixed_100111000

private theorem check_100111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100111000) (cross:=mixed_100111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100111000) (ps:=profiles) box_100111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt65 pt60 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw47,pw32,pw151] (by decide +kernel) (gx:=gap18Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_100111001 : RayRectangle := box_10011100.half true true

private theorem check_100111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111001 :=
  adaptiveCornerCheck_omitted (r:=box_100111001) (main:=2) ![⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100 :=
  adaptiveCornerCheck_split box_10011100 true check_100111000 check_100111001

private def box_10011101 : RayRectangle := box_1001110.half false true

private theorem check_10011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011101 :=
  adaptiveCornerCheck_omitted (r:=box_10011101) (main:=2) ![⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110 :=
  adaptiveCornerCheck_split box_1001110 false check_10011100 check_10011101

private def box_1001111 : RayRectangle := box_100111.half true true

private theorem check_1001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001111 :=
  adaptiveCornerCheck_omitted (r:=box_1001111) (main:=2) ![⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111 :=
  adaptiveCornerCheck_split box_100111 true check_1001110 check_1001111

private theorem check_10011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011 :=
  adaptiveCornerCheck_split box_10011 true check_100110 check_100111

private theorem check_1001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001 :=
  adaptiveCornerCheck_split box_1001 false check_10010 check_10011

private theorem check_100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half true false

private def box_10100 : RayRectangle := box_1010.half false false

private def box_101000 : RayRectangle := box_10100.half true false

private def pw300 := cornerPower qLo qHi (3286431/4194304:ℚ) (6793543890309,6793543890330) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (2237855/4194304:ℚ) (3694689209848,3694689209876) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (3005025/4194304:ℚ) (5894930690712,5894930690736) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (4335007/4194304:ℚ) (10536887706966,10536887706972) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw7,pw162,![pw300,pw301,pw302,pw303]⟩

private def pw304 := cornerPower qLo qHi (26602419/33554432:ℚ) (6921340148092,6921340148113) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (32117837/33554432:ℚ) (9329964764879,9329964764887) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (34991027/33554432:ℚ) (10687031555708,10687031555716) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw162,pw0,![pw304,pw304,pw305,pw306]⟩

private def pw307 := cornerPower qLo qHi (30081413/33554432:ℚ) (8409901310663,8409901310676) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (21692805/33554432:ℚ) (5009033422478,5009033422504) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (28638843/33554432:ℚ) (7779710197169,7779710197186) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw162,pw162,![pw307,pw308,pw309,pw307]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw93.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw93 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101000 : Fin 3 → ℚ := ![(128381/262144:ℚ), (-934447/4194304:ℚ), (-17320555/16777216:ℚ)]

private def mixed_101000 : ℚ := (549919/1048576:ℚ)

private def form_101000 : CornerBilinear := cornerBilinearOf 2 shift_101000 mixed_101000

private theorem check_101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101000) (cross:=mixed_101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101000) (ps:=profiles) box_101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt67 pt68 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw151,pw56,pw62,pw189] (by decide +kernel) (gx:=gap19Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_101001 : RayRectangle := box_10100.half true true

private def box_1010010 : RayRectangle := box_101001.half false false

private def pw310 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw311 := cornerPower qLo qHi (14093005/16777216:ℚ) (7585645095108,7585645095125) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (9898701/16777216:ℚ) (4333302569319,4333302569346) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (13169971/16777216:ℚ) (6813415042425,6813415042445) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (16190157/16777216:ℚ) (9451102548808,9451102548815) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw310,pw162,![pw311,pw312,pw313,pw314]⟩

private def pw315 := cornerPower qLo qHi (3976517/4194304:ℚ) (9189606736655,9189606736663) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (1879365/4194304:ℚ) (2801591258142,2801591258169) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (2839227/4194304:ℚ) (5387813947532,5387813947557) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (3452229/4194304:ℚ) (7344717269653,7344717269671) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw310,pw7,![pw315,pw316,pw317,pw318]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw16.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap32Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010010 : Fin 3 → ℚ := ![(262779/2097152:ℚ), (467863/4194304:ℚ), (-13115307/16777216:ℚ)]

private def mixed_1010010 : ℚ := (20063/524288:ℚ)

private def form_1010010 : CornerBilinear := cornerBilinearOf 2 shift_1010010 mixed_1010010

private theorem check_1010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010010) (cross:=mixed_1010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010010) (ps:=profiles) box_1010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt38 pt70 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw33,pw56,pw201] (by decide +kernel) (gx:=gap31Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_1010011 : RayRectangle := box_101001.half false true

private def box_10100110 : RayRectangle := box_1010011.half true false

private def pw319 := cornerPower qLo qHi (7494899/8388608:ℚ) (8364829852998,8364829853011) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (4349171/8388608:ℚ) (3530502166792,3530502166819) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (6136589/8388608:ℚ) (6092856548377,6092856548400) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw310,pw310,![pw319,pw320,pw321,pw319]⟩

private def pw322 := cornerPower qLo qHi (31868433/33554432:ℚ) (9215395648385,9215395648393) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (19285521/33554432:ℚ) (4157068413632,4157068413660) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (26851823/33554432:ℚ) (7024468760729,7024468760749) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (27674129/33554432:ℚ) (7368460976433,7368460976451) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw162,pw310,![pw322,pw323,pw324,pw325]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw17.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap34Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw17.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw326 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_10100110 : Fin 3 → ℚ := ![(241145/2097152:ℚ), (16921/131072:ℚ), (-12890275/16777216:ℚ)]

private def mixed_10100110 : ℚ := (3283/131072:ℚ)

private def form_10100110 : CornerBilinear := cornerBilinearOf 2 shift_10100110 mixed_10100110

private theorem check_10100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100110) (cross:=mixed_10100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100110) (ps:=profiles) box_10100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt72 pt69 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw78,pw326,pw62] (by decide +kernel) (gx:=gap33Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private def box_10100111 : RayRectangle := box_1010011.half true true

private def box_101001110 : RayRectangle := box_10100111.half false false

private def pw327 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw328 := cornerPower qLo qHi (15461893/16777216:ℚ) (8786210750204,8786210750215) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (9170437/16777216:ℚ) (3838990189582,3838990189610) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (12849659/16777216:ℚ) (6552642867065,6552642867087) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (14413317/16777216:ℚ) (7860719162185,7860719162200) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw327,pw310,![pw328,pw329,pw330,pw331]⟩

private def pw332 := cornerPower qLo qHi (16375509/16777216:ℚ) (9623169388631,9623169388636) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (7986901/16777216:ℚ) (3083902648958,3083902648985) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (11936043/16777216:ℚ) (5829726809039,5829726809063) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (13229781/16777216:ℚ) (6862522668165,6862522668185) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw327,pw7,![pw332,pw333,pw334,pw335]⟩

private def gap35Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (11/16:ℚ) pw17.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap36Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101001110 : Fin 3 → ℚ := ![(65463/524288:ℚ), (52883/524288:ℚ), (-3297145/4194304:ℚ)]

private def mixed_101001110 : ℚ := (1327/32768:ℚ)

private def form_101001110 : CornerBilinear := cornerBilinearOf 2 shift_101001110 mixed_101001110

private theorem check_101001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101001110) (cross:=mixed_101001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101001110) (ps:=profiles) box_101001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt71 pt74 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw178,pw45,pw151] (by decide +kernel) (gx:=gap35Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private def box_101001111 : RayRectangle := box_10100111.half false true

private theorem check_101001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001111 :=
  adaptiveCornerCheck_omitted (r:=box_101001111) (main:=2) ![⟨(5924903518724,5924903518747),
    (8031758343689,8031758343724),
    (8451144436577,8451144436606)⟩,⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100111 :=
  adaptiveCornerCheck_split box_10100111 false check_101001110 check_101001111

private theorem check_1010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011 :=
  adaptiveCornerCheck_split box_1010011 true check_10100110 check_10100111

private theorem check_101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001 :=
  adaptiveCornerCheck_split box_101001 false check_1010010 check_1010011

private theorem check_10100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100 :=
  adaptiveCornerCheck_split box_10100 true check_101000 check_101001

private def box_10101 : RayRectangle := box_1010.half false true

private def box_101010 : RayRectangle := box_10101.half true false

private def box_1010100 : RayRectangle := box_101010.half false false

private def pw336 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw337 := cornerPower qLo qHi (445353/524288:ℚ) (7721128560443,7721128560459) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (537687/524288:ℚ) (10408079115210,10408079115216) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (510889/524288:ℚ) (9597976605553,9597976605558) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw336,pw0,![pw337,pw337,pw338,pw339]⟩

private def pw340 := cornerPower qLo qHi (3997185/4194304:ℚ) (9265424463029,9265424463037) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (2948609/4194304:ℚ) (5720487372315,5720487372339) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (3867135/4194304:ℚ) (8792198149514,8792198149525) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (3472897/4194304:ℚ) (7414532810452,7414532810470) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw336,pw162,![pw340,pw341,pw342,pw343]⟩

private def gap37Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw93.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw93 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010100 : Fin 3 → ℚ := ![(213403/2097152:ℚ), (345337/2097152:ℚ), (-12438685/16777216:ℚ)]

private def mixed_1010100 : ℚ := (2053/262144:ℚ)

private def form_1010100 : CornerBilinear := cornerBilinearOf 2 shift_1010100 mixed_1010100

private theorem check_1010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010100) (cross:=mixed_1010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010100) (ps:=profiles) box_1010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt69 pt76 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw326,pw70,pw201] (by decide +kernel) (gx:=gap37Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_1010101 : RayRectangle := box_101010.half false true

private def box_10101010 : RayRectangle := box_1010101.half true false

private def pw344 := cornerPower qLo qHi (30226003/33554432:ℚ) (8474060613240,8474060613252) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (26031699/33554432:ℚ) (6687472984765,6687472984786) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (32688557/33554432:ℚ) (9594097123668,9594097123674) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw336,pw336,![pw344,pw345,pw346,pw344]⟩

private def pw347 := cornerPower qLo qHi (7600691/8388608:ℚ) (8552739441007,8552739441019) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (9176525/8388608:ℚ) (11529091226033,11529091226047) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw347,pw347,pw348,pw347]⟩

private def pw349 := cornerPower qLo qHi (32125317/33554432:ℚ) (9333408929364,9333408929371) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (27931013/33554432:ℚ) (7477162306088,7477162306105) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (34983547/33554432:ℚ) (10683410844916,10683410844923) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw0,pw336,![pw349,pw350,pw351,pw350]⟩

private def gap38Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw326.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw326 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap39Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw326.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw326 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101010 : Fin 3 → ℚ := ![(50961/524288:ℚ), (367735/2097152:ℚ), (-3064877/4194304:ℚ)]

private def mixed_10101010 : ℚ := (429/131072:ℚ)

private def form_10101010 : CornerBilinear := cornerBilinearOf 2 shift_10101010 mixed_10101010

private theorem check_10101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101010) (cross:=mixed_10101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101010) (ps:=profiles) box_10101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt76 pt78 pt79 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw151,pw88,pw79] (by decide +kernel) (gx:=gap38Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private def box_10101011 : RayRectangle := box_1010101.half true true

private def box_101010110 : RayRectangle := box_10101011.half false false

private def pw352 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw353 := cornerPower qLo qHi (15587823/16777216:ℚ) (8899899974050,8899899974060) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (13490671/16777216:ℚ) (7078246685123,7078246685142) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (16918033/16777216:ℚ) (10133357606942,10133357606946) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (14539247/16777216:ℚ) (7969851534239,7969851534254) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw352,pw336,![pw353,pw354,pw355,pw356]⟩

private def pw357 := cornerPower qLo qHi (32925721/33554432:ℚ) (9704656557721,9704656557726) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (24537113/33554432:ℚ) (6089220597283,6089220597306) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (32085991/33554432:ℚ) (9315306532149,9315306532157) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (26634265/33554432:ℚ) (6934477110420,6934477110440) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw352,pw162,![pw357,pw358,pw359,pw360]⟩

private def gap40Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw326.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw326 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap41Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw93.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw93 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101010110 : Fin 3 → ℚ := ![(108747/1048576:ℚ), (326047/2097152:ℚ), (-392235/524288:ℚ)]

private def mixed_101010110 : ℚ := (701/65536:ℚ)

private def form_101010110 : CornerBilinear := cornerBilinearOf 2 shift_101010110 mixed_101010110

private theorem check_101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010110) (cross:=mixed_101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010110) (ps:=profiles) box_101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt78 pt77 pt81 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw56,pw70,pw151] (by decide +kernel) (gx:=gap40Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private def box_101010111 : RayRectangle := box_10101011.half false true

private theorem check_101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010111 :=
  adaptiveCornerCheck_omitted (r:=box_101010111) (main:=2) ![⟨(9509246078619,9509246078626),
    (9629511313651,9629511313660),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101011 :=
  adaptiveCornerCheck_split box_10101011 false check_101010110 check_101010111

private theorem check_1010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101 :=
  adaptiveCornerCheck_split box_1010101 true check_10101010 check_10101011

private theorem check_101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010 :=
  adaptiveCornerCheck_split box_101010 false check_1010100 check_1010101

private def box_101011 : RayRectangle := box_10101.half true true

private def box_1010110 : RayRectangle := box_101011.half true false

private def box_10101100 : RayRectangle := box_1010110.half false false

private def box_101011000 : RayRectangle := box_10101100.half false false

private def pw361 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw362 := cornerPower qLo qHi (31029373/33554432:ℚ) (8833806885357,8833806885367) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (22640765/33554432:ℚ) (5360375549957,5360375549982) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (29788035/33554432:ℚ) (8280273877890,8280273877903) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (28932221/33554432:ℚ) (7906402998607,7906402998623) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw361,pw162,![pw362,pw363,pw364,pw365]⟩

private def pw366 := cornerPower qLo qHi (16406743/16777216:ℚ) (9652277368578,9652277368583) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (10115287/16777216:ℚ) (4484537573813,4484537573840) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (14001961/16777216:ℚ) (7508120925074,7508120925092) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (13261015/16777216:ℚ) (6888219372042,6888219372062) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw361,pw310,![pw366,pw367,pw368,pw369]⟩

private def gap42Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) pw93.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw93 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101011000 : Fin 3 → ℚ := ![(59029/524288:ℚ), (17203/131072:ℚ), (-12860101/16777216:ℚ)]

private def mixed_101011000 : ℚ := (2907/131072:ℚ)

private def form_101011000 : CornerBilinear := cornerBilinearOf 2 shift_101011000 mixed_101011000

private theorem check_101011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101011000) (cross:=mixed_101011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101011000) (ps:=profiles) box_101011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt69 pt73 pt83 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw31,pw151,pw151] (by decide +kernel) (gx:=gap42Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private def box_101011001 : RayRectangle := box_10101100.half false true

private theorem check_101011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011001 :=
  adaptiveCornerCheck_omitted (r:=box_101011001) (main:=2) ![⟨(7639265736443,7639265736460),
    (8856253776909,8856253776931),
    (9248618931175,9248618931191)⟩,⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101100 :=
  adaptiveCornerCheck_split box_10101100 false check_101011000 check_101011001

private def box_10101101 : RayRectangle := box_1010110.half false true

private theorem check_10101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101101 :=
  adaptiveCornerCheck_omitted (r:=box_10101101) (main:=2) ![⟨(9027666856548,9027666856557),
    (9248618931175,9248618931191),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110 :=
  adaptiveCornerCheck_split box_1010110 false check_10101100 check_10101101

private def box_1010111 : RayRectangle := box_101011.half true true

private theorem check_1010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010111 :=
  adaptiveCornerCheck_omitted (r:=box_1010111) (main:=2) ![⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011 :=
  adaptiveCornerCheck_split box_101011 true check_1010110 check_1010111

private theorem check_10101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101 :=
  adaptiveCornerCheck_split box_10101 true check_101010 check_101011

private theorem check_1010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_split box_1010 false check_10100 check_10101

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half true false

private def box_101100 : RayRectangle := box_10110.half false false

private def box_1011000 : RayRectangle := box_101100.half true false

private def box_10110000 : RayRectangle := box_1011000.half false false

private def box_101100000 : RayRectangle := box_10110000.half false false

private def pw370 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.1)

private def pw371 := cornerPower qLo qHi (30874291/33554432:ℚ) (8763932253720,8763932253731) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (14097075/33554432:ℚ) (2529705856348,2529705856374) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (21554509/33554432:ℚ) (4958514328010,4958514328036) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (28777139/33554432:ℚ) (7839338041593,7839338041608) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw370,pw7,![pw371,pw372,pw373,pw374]⟩

private def pw375 := cornerPower qLo qHi (32759279/33554432:ℚ) (9627016874008,9627016874013) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (11787759/33554432:ℚ) (1905118466685,1905118466709) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (19669521/33554432:ℚ) (4289021937152,4289021937179) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (26467823/33554432:ℚ) (6865918861532,6865918861553) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw370,pw152,![pw375,pw376,pw377,pw378]⟩

private def gap43Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (9/16:ℚ) pw16.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((9/16:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101100000 : Fin 3 → ℚ := ![(75093/524288:ℚ), (63035/1048576:ℚ), (-13551517/16777216:ℚ)]

private def mixed_101100000 : ℚ := (4783/65536:ℚ)

private def form_101100000 : CornerBilinear := cornerBilinearOf 2 shift_101100000 mixed_101100000

private theorem check_101100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101100000) (cross:=mixed_101100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101100000) (ps:=profiles) box_101100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt62 pt85 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw32,pw78,pw151] (by decide +kernel) (gx:=gap43Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_101100001 : RayRectangle := box_10110000.half false true

private theorem check_101100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100001 :=
  adaptiveCornerCheck_omitted (r:=box_101100001) (main:=2) ![⟨(4376936354876,4376936354903),
    (7142184228789,7142184228836),
    (7596218781107,7596218781148)⟩,⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110000 :=
  adaptiveCornerCheck_split box_10110000 false check_101100000 check_101100001

private def box_10110001 : RayRectangle := box_1011000.half false true

private theorem check_10110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110001 :=
  adaptiveCornerCheck_omitted (r:=box_10110001) (main:=2) ![⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000 :=
  adaptiveCornerCheck_split box_1011000 false check_10110000 check_10110001

private def box_1011001 : RayRectangle := box_101100.half true true

private theorem check_1011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011001 :=
  adaptiveCornerCheck_omitted (r:=box_1011001) (main:=2) ![⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100 :=
  adaptiveCornerCheck_split box_101100 true check_1011000 check_1011001

private def box_101101 : RayRectangle := box_10110.half false true

private theorem check_101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101101 :=
  adaptiveCornerCheck_omitted (r:=box_101101) (main:=2) ![⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3333333333331,3333333333358),
    (4444444444440,4444444444509),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110 :=
  adaptiveCornerCheck_split box_10110 false check_101100 check_101101

private def box_10111 : RayRectangle := box_1011.half true true

private theorem check_10111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10111 :=
  adaptiveCornerCheck_omitted (r:=box_10111) (main:=2) ![⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (0,0),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011 :=
  adaptiveCornerCheck_split box_1011 true check_10110 check_10111

private theorem check_101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_split box_101 true check_1010 check_1011

private theorem check_10 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 false check_100 check_101

private def box_11 : RayRectangle := box_1.half true true

private def box_110 : RayRectangle := box_11.half false false

private def box_1100 : RayRectangle := box_110.half true false

private def box_11000 : RayRectangle := box_1100.half false false

private def box_110000 : RayRectangle := box_11000.half true false

private def box_1100000 : RayRectangle := box_110000.half false false

private def box_11000000 : RayRectangle := box_1100000.half true false

private def box_110000000 : RayRectangle := box_11000000.half false false

private def box_1100000000 : RayRectangle := box_110000000.half true false

private def box_11000000000 : RayRectangle := box_1100000000.half false false

private def box_110000000000 : RayRectangle := box_11000000000.half true false

private def box_1100000000000 : RayRectangle := box_110000000000.half false false

private def pw379 := cornerPower qLo qHi (16319685/16777216:ℚ) (9571226054245,9571226054251) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (981819/16777216:ℚ) (111233348196,111233348203) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (457531/16777216:ℚ) (33162262841,33162262846) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (15795397/16777216:ℚ) (9088471763480,9088471763489) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw3,pw117,![pw379,pw380,pw381,pw382]⟩

private def pw383 := cornerPower qLo qHi (8121409/8388608:ℚ) (9499872496376,9499872496382) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (267199/8388608:ℚ) (42417087211,42417087216) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (398271/8388608:ℚ) (79851734433,79851734438) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (7990337/8388608:ℚ) (9258017090290,9258017090298) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw136,pw3,![pw383,pw384,pw385,pw386]⟩

private def pw387 := cornerPower qLo qHi (16471727/16777216:ℚ) (9712941976863,9712941976868) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (829777/16777216:ℚ) (85196496821,85196496827) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (567633/16777216:ℚ) (46673601724,46673601729) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (15685295/16777216:ℚ) (8988267237226,8988267237235) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw136,pw117,![pw387,pw388,pw389,pw390]⟩

private def gap44Cap : ℚ := 4*(pw145.cert.values.hi)

private theorem gap44 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_uniform pw145 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000000 : Fin 3 → ℚ := ![(-147/16384:ℚ), (53029/262144:ℚ), (-3860981/4194304:ℚ)]

private def mixed_1100000000000 : ℚ := (-9897/2048:ℚ)

private def form_1100000000000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000000 mixed_1100000000000

private theorem check_1100000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000000) (cross:=mixed_1100000000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000000) (ps:=profiles) box_1100000000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt87 pt88 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw118,pw118,pw62] (by decide +kernel) (gx:=gap44Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_1100000000001 : RayRectangle := box_110000000000.half false true

private def pw391 := cornerPower qLo qHi (16614025/16777216:ℚ) (9846270816679,9846270816683) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (687479/16777216:ℚ) (63230585118,63230585124) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (15565449/16777216:ℚ) (8879661401029,8879661401039) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw117,pw117,![pw391,pw392,pw392,pw393]⟩

private def gap45Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw146.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw146 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000001 : Fin 3 → ℚ := ![(18811/262144:ℚ), (107733/524288:ℚ), (-15465087/16777216:ℚ)]

private def mixed_1100000000001 : ℚ := (-41263/8192:ℚ)

private def form_1100000000001 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001 mixed_1100000000001

private theorem check_1100000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001) (cross:=mixed_1100000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001) (ps:=profiles) box_1100000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt88 pt89 pt47 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw118,pw118,pw62] (by decide +kernel) (gx:=gap45Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_110000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000 :=
  adaptiveCornerCheck_split box_110000000000 false check_1100000000000 check_1100000000001

private def box_110000000001 : RayRectangle := box_11000000000.half true true

private def box_1100000000010 : RayRectangle := box_110000000001.half false false

private def pw394 := cornerPower qLo qHi (33325231/33554432:ℚ) (9891952118063,9891952118067) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (2326353/33554432:ℚ) (145515995982,145515995989) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (753489/33554432:ℚ) (24373346272,24373346276) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (30703791/33554432:ℚ) (8687347412301,8687347412312) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw136,pw103,![pw394,pw395,pw396,pw397]⟩

private def shift_1100000000010 : Fin 3 → ℚ := ![(-4451/262144:ℚ), (5625/16384:ℚ), (-7758933/8388608:ℚ)]

private def mixed_1100000000010 : ℚ := (-37489/8192:ℚ)

private def form_1100000000010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000010 mixed_1100000000010

private theorem check_1100000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000010) (cross:=mixed_1100000000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000010) (ps:=profiles) box_1100000000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt87 pt25 pt89 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw105,pw118,pw62] (by decide +kernel) (gx:=gap44Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_1100000000011 : RayRectangle := box_110000000001.half false true

private theorem check_1100000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000011 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000011) (main:=2) ![⟨(26083779124,26083779128),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8908720203670,8908720203680),
    (9440428223900,9440428223913),
    (9723070854223,9723070854231)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001 :=
  adaptiveCornerCheck_split box_110000000001 false check_1100000000010 check_1100000000011

private theorem check_11000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000 :=
  adaptiveCornerCheck_split box_11000000000 true check_110000000000 check_110000000001

private def box_11000000001 : RayRectangle := box_1100000000.half false true

private def box_110000000010 : RayRectangle := box_11000000001.half true false

private def box_1100000000100 : RayRectangle := box_110000000010.half true false

private def box_11000000001000 : RayRectangle := box_1100000000100.half true false

private def pw398 := cornerPower qLo qHi (32861927/33554432:ℚ) (9674871567774,9674871567779) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (954649/33554432:ℚ) (35464732748,35464732753) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (1741081/33554432:ℚ) (91924797757,91924797763) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (31551207/33554432:ℚ) (9070427354092,9070427354101) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw117,pw145,![pw398,pw399,pw400,pw401]⟩

private def pw402 := cornerPower qLo qHi (8326013/8388608:ℚ) (9881989980417,9881989980421) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (128131/8388608:ℚ) (13232793637,13232793640) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (586883/8388608:ℚ) (147621291127,147621291134) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (7736189/8388608:ℚ) (8795655979362,8795655979372) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw103,pw145,![pw402,pw403,pw404,pw405]⟩

private def pw406 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap46Cap : ℚ := 4*(pw406.cert.values.hi)

private theorem gap46 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_uniform pw406 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001000 : Fin 3 → ℚ := ![(53565/262144:ℚ), (23081/131072:ℚ), (-15534595/16777216:ℚ)]

private def mixed_11000000001000 : ℚ := (-24967/4096:ℚ)

private def form_11000000001000 : CornerBilinear := cornerBilinearOf 2 shift_11000000001000 mixed_11000000001000

private theorem check_11000000001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001000) (cross:=mixed_11000000001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001000) (ps:=profiles) box_11000000001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt92 pt48 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw119,pw105,pw62] (by decide +kernel) (gx:=gap21Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel) hx hy)

private def box_11000000001001 : RayRectangle := box_1100000000100.half true true

private def pw407 := cornerPower qLo qHi (32989251/33554432:ℚ) (9734351855134,9734351855139) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (1089469/33554432:ℚ) (43724798948,43724798953) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (1613757/33554432:ℚ) (81500316080,81500316085) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (31416387/33554432:ℚ) (9009073528357,9009073528366) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw117,pw136,![pw407,pw408,pw409,pw410]⟩

private def pw411 := cornerPower qLo qHi (33454847/33554432:ℚ) (9953001313368,9953001313372) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (623873/33554432:ℚ) (18070858372,18070858375) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (2196737/33554432:ℚ) (132876767020,132876767027) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (30833407/33554432:ℚ) (8745545455023,8745545455034) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw103,pw136,![pw411,pw412,pw413,pw414]⟩

private def pw415 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.1)

private def gap47Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (1/64:ℚ) pw415.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw415 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001 : Fin 3 → ℚ := ![(52817/262144:ℚ), (27219/131072:ℚ), (-15538733/16777216:ℚ)]

private def mixed_11000000001001 : ℚ := (-23471/4096:ℚ)

private def form_11000000001001 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001 mixed_11000000001001

private theorem check_11000000001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001) (cross:=mixed_11000000001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001) (ps:=profiles) box_11000000001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt92 pt94 pt93 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw118,pw105,pw62] (by decide +kernel) (gx:=gap21Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel) hx hy)

private theorem check_1100000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100 :=
  adaptiveCornerCheck_split box_1100000000100 true check_11000000001000 check_11000000001001

private def box_1100000000101 : RayRectangle := box_110000000010.half true true

private def box_11000000001010 : RayRectangle := box_1100000000101.half false false

private def pw416 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw417 := cornerPower qLo qHi (33233087/33554432:ℚ) (9848636611726,9848636611730) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (845633/33554432:ℚ) (29263732225,29263732229) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (1894209/33554432:ℚ) (105064608790,105064608796) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (31135935/33554432:ℚ) (8881938680080,8881938680090) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw416,pw136,![pw417,pw418,pw419,pw420]⟩

private def pw421 := cornerPower qLo qHi (16746431/16777216:ℚ) (9970932675864,9970932675867) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (555073/16777216:ℚ) (45047364813,45047364818) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (817217/16777216:ℚ) (83161620842,83161620848) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (15435711/16777216:ℚ) (8762641510792,8762641510802) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw416,pw117,![pw421,pw422,pw423,pw424]⟩

private def gap48Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (3/64:ℚ) pw119.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw119 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001010 : Fin 3 → ℚ := ![(9821/65536:ℚ), (65297/262144:ℚ), (-3881879/4194304:ℚ)]

private def mixed_11000000001010 : ℚ := (-1311/256:ℚ)

private def form_11000000001010 : CornerBilinear := cornerBilinearOf 2 shift_11000000001010 mixed_11000000001010

private theorem check_11000000001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001010) (cross:=mixed_11000000001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001010) (ps:=profiles) box_11000000001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt94 pt90 pt96 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw118,pw118,pw76] (by decide +kernel) (gx:=gap48Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private def box_11000000001011 : RayRectangle := box_1100000000101.half false true

private theorem check_11000000001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001011 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001011) (main:=2) ![⟨(99907920551,99907920557),
    (1669361864012,1669361864069),
    (1975308641971,1975308642033)⟩,⟨(26083779124,26083779128),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9440428223900,9440428223913),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101 :=
  adaptiveCornerCheck_split box_1100000000101 false check_11000000001010 check_11000000001011

private theorem check_110000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010 :=
  adaptiveCornerCheck_split box_110000000010 true check_1100000000100 check_1100000000101

private def box_110000000011 : RayRectangle := box_11000000001.half true true

private theorem check_110000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000011 :=
  adaptiveCornerCheck_omitted (r:=box_110000000011) (main:=2) ![⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9248618931175,9248618931191),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001 :=
  adaptiveCornerCheck_split box_11000000001 true check_110000000010 check_110000000011

private theorem check_1100000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000 :=
  adaptiveCornerCheck_split box_1100000000 false check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half true true

private theorem check_1100000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000001 :=
  adaptiveCornerCheck_omitted (r:=box_1100000001) (main:=2) ![⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000 :=
  adaptiveCornerCheck_split box_110000000 true check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half false true

private theorem check_110000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001 :=
  adaptiveCornerCheck_omitted (r:=box_110000001) (main:=2) ![⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000 :=
  adaptiveCornerCheck_split box_11000000 false check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half true true

private theorem check_11000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000001 :=
  adaptiveCornerCheck_omitted (r:=box_11000001) (main:=2) ![⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000 :=
  adaptiveCornerCheck_split box_1100000 true check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half false true

private theorem check_1100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001 :=
  adaptiveCornerCheck_omitted (r:=box_1100001) (main:=2) ![⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(370370370368,370370370380),
    (0,0),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000 :=
  adaptiveCornerCheck_split box_110000 false check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half true true

private theorem check_110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110001 :=
  adaptiveCornerCheck_omitted (r:=box_110001) (main:=2) ![⟨(370370370368,370370370380),
    (0,0),
    (4444444444440,4444444444509)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3333333333331,3333333333358),
    (4444444444440,4444444444509),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_split box_11000 true check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half false true

private theorem check_11001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_omitted (r:=box_11001) (main:=2) ![⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(1111111111109,1111111111128),
    (0,0),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (0,0),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_split box_1100 false check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half true true

private theorem check_1101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_omitted (r:=box_1101) (main:=2) ![⟨(1111111111109,1111111111128),
    (0,0),
    (6666666666663,6666666666715)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(0,0),
    (6666666666663,6666666666715),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 true check_1100 check_1101

private def box_111 : RayRectangle := box_11.half false true

private def box_1110 : RayRectangle := box_111.half true false

private def pw425 := cornerPower qLo qHi (36761355/33554432:ℚ) (11556610599197,11556610599212) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (3206923/33554432:ℚ) (242033221983,242033221992) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (13570293/33554432:ℚ) (2381524678621,2381524678647) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (19984139/33554432:ℚ) (4398263929450,4398263929477) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw425,pw426,pw427,pw428]⟩

private def pw429 := cornerPower qLo qHi (23822599/16777216:ℚ) (17431752157381,17431752157449) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (1343225/16777216:ℚ) (182799868966,182799868974) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (7045383/16777216:ℚ) (2527911685980,2527911686006) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw429,pw430,pw430,pw431]⟩

private def pw432 := cornerPower qLo qHi (43098141/33554432:ℚ) (14869594575775,14869594575817) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (9543709/33554432:ℚ) (1363197062818,1363197062839) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (24010723/33554432:ℚ) (5883478538922,5883478538946) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw432,pw433,pw434,pw433]⟩

private def pw435 := cornerPower qLo qHi (26160369/16777216:ℚ) (20219818706404,20219818706502) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (994545/16777216:ℚ) (113527144643,113527144650) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (7394063/16777216:ℚ) (2729053791005,2729053791031) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw435,pw436,pw437,pw436]⟩

private def pw438 := cornerPower (2-qHi) (2-qLo) (16/25:ℚ) (8309165726911,8309165726954) (by decide +kernel)

private def shift_1110 : Fin 3 → ℚ := ![(1025911/4194304:ℚ), (-4156481/8388608:ℚ), (-13647353/16777216:ℚ)]

private def mixed_1110 : ℚ := (830623/2097152:ℚ)

private def form_1110 : CornerBilinear := cornerBilinearOf 2 shift_1110 mixed_1110

private theorem check_1110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110) (cross:=mixed_1110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110) (ps:=profiles) box_1110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt98 pt99 pt100 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw438,pw19,pw18,pw17] (by decide +kernel) (gx:=gap6Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_1111 : RayRectangle := box_111.half true true

private def pw439 := cornerPower qLo qHi (50875399/33554432:ℚ) (19341695924152,19341695924241) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (16233465/33554432:ℚ) (3163734604140,3163734604168) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (543751/33554432:ℚ) (14533247427,14533247431) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw439,pw440,pw441,pw441]⟩

private def pw442 := cornerPower qLo qHi (63526931/33554432:ℚ) (27501998785476,27501998785666) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (3581933/33554432:ℚ) (288402505129,288402505139) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw442,pw443,pw443,pw443]⟩

private def pw444 := cornerPower (2-qHi) (2-qLo) (32/61:ℚ) (7650940999994,7650941000050) (HlawkaLower.criticalCornerPowers.2.2.2.2.2.1.2.2.2.2.2.1)

private def pw445 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def shift_1111 : Fin 3 → ℚ := ![(2922265/2097152:ℚ), (13134399/8388608:ℚ), (-30938233/16777216:ℚ)]

private def mixed_1111 : ℚ := (-996999/524288:ℚ)

private def form_1111 : CornerBilinear := cornerBilinearOf 2 shift_1111 mixed_1111

private theorem check_1111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111) (cross:=mixed_1111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111) (ps:=profiles) box_1111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt99 pt102 pt101 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw444,pw16,pw445,pw32] (by decide +kernel) (gx:=gap6Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_split box_111 true check_1110 check_1111

private theorem check_11 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 false check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 true check_10 check_11

private theorem check_root : AdaptiveCornerCheck 2 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(69/440:ℚ), (173/440:ℚ), (9/20:ℚ), (0:ℚ)], ![(621/4000:ℚ), (1557/4000:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(69/440:ℚ), (367/990:ℚ), (1871/3960:ℚ), (0:ℚ)], ![(621/4000:ℚ), (367/1000:ℚ), (1871/4000:ℚ), (1/100:ℚ)], ![(133/990:ℚ), (173/440:ℚ), (1871/3960:ℚ), (0:ℚ)], ![(133/1000:ℚ), (1557/4000:ℚ), (1871/4000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(9/20:ℚ), (173/440:ℚ), (69/440:ℚ)], ![(2570128394551/5808000000000:ℚ), (50211045713647/127776000000000:ℚ), (21022129606231/127776000000000:ℚ)], ![(1871/3960:ℚ), (367/990:ℚ), (69/440:ℚ)], ![(531152530375451/1149984000000000:ℚ), (35760327525029/95832000000000:ℚ), (189707539324201/1149984000000000:ℚ)], ![(1871/3960:ℚ), (173/440:ℚ), (133/990:ℚ)], ![(532301084858579/1149984000000000:ℚ), (453556338774073/1149984000000000:ℚ), (13677214697279/95832000000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 2 x y) h := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  obtain ⟨h,H⟩ := check_root x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaExplicitHighZeroBox11000Ray2
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox0Ray0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(11/40:ℚ), (11/40:ℚ), (9/20:ℚ), (0:ℚ)],![(9/20:ℚ), (11/40:ℚ), (11/40:ℚ)]⟩,
  ⟨![(1089/4000:ℚ), (1089/4000:ℚ), (891/2000:ℚ), (1/100:ℚ)],![(459557793/1048576000:ℚ), (2354357963/8388608000:ℚ), (2357787693/8388608000:ℚ)]⟩,
  ⟨![(17/90:ℚ), (13/36:ℚ), (9/20:ℚ), (0:ℚ)],![(9/20:ℚ), (13/36:ℚ), (17/90:ℚ)]⟩,
  ⟨![(187/1000:ℚ), (143/400:ℚ), (891/2000:ℚ), (1/100:ℚ)],![(919343181/2097152000:ℚ), (306886899/838860800:ℚ), (821183143/4194304000:ℚ)]⟩,
  ⟨![(25/99:ℚ), (25/99:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (25/99:ℚ), (25/99:ℚ)]⟩,
  ⟨![(1/4:ℚ), (1/4:ℚ), (49/100:ℚ), (1/100:ℚ)],![(25310971/52428800:ℚ), (108385573/419430400:ℚ), (108557059/419430400:ℚ)]⟩,
  ⟨![(19/132:ℚ), (13/36:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (13/36:ℚ), (19/132:ℚ)]⟩,
  ⟨![(57/400:ℚ), (143/400:ℚ), (49/100:ℚ), (1/100:ℚ)],![(809971751/1677721600:ℚ), (122776771/335544320:ℚ), (126932997/838860800:ℚ)]⟩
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

private def box_0 : RayRectangle := box_root.half true false

private def box_00 : RayRectangle := box_0.half false false

private def box_000 : RayRectangle := box_00.half false false

private def box_0000 : RayRectangle := box_000.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.1)

private def pw1 := cornerPower qLo qHi (18375403/33554432:ℚ) (3850451624063,3850451624090) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (48733461/33554432:ℚ) (18067020785055,18067020785130) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw4 := cornerPower qLo qHi (5872781/33554432:ℚ) (631440215142,631440215157) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (44458867/33554432:ℚ) (15620534434594,15620534434644) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (22649997/33554432:ℚ) (5363840290331,5363840290357) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (834739/2097152:ℚ) (2322145692011,2322145692037) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (2310989/2097152:ℚ) (11663654597732,11663654597747) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (1883315/2097152:ℚ) (8432789236829,8432789236841) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (1445083/33554432:ℚ) (68417581121,68417581127) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (32109349/33554432:ℚ) (9326057035279,9326057035287) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (18222299/33554432:ℚ) (3799726928080,3799726928108) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def pw16 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def pw17 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def pw18 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_0000 : Fin 3 → ℚ := ![(2475741/16777216:ℚ), (4552791/8388608:ℚ), (-732563/2097152:ℚ)]

private def mixed_0000 : ℚ := (591881/4194304:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 0 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half true true

private def pw19 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw20 := cornerPower qLo qHi (188427/2097152:ℚ) (219461176803,219461176811) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (2285579/2097152:ℚ) (11461045294437,11461045294451) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (1908725/2097152:ℚ) (8613831182590,8613831182602) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw19,![pw20,pw21,pw22,pw20]⟩

private def pw23 := cornerPower qLo qHi (2048113/8388608:ℚ) (1070213498043,1070213498062) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (6242417/8388608:ℚ) (6260232625581,6260232625603) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (6340495/8388608:ℚ) (6416841060328,6416841060350) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (2146191/8388608:ℚ) (1152572023881,1152572023901) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw19,![pw23,pw24,pw25,pw26]⟩

private def gap1Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw27 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw28 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def pw29 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def shift_0001 : Fin 3 → ℚ := ![(425893/2097152:ℚ), (802747/2097152:ℚ), (-1998849/8388608:ℚ)]

private def mixed_0001 : ℚ := (-374961/2097152:ℚ)

private def form_0001 : CornerBilinear := cornerBilinearOf 0 shift_0001 mixed_0001

private theorem check_0001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001) (cross:=mixed_0001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001) (ps:=profiles) box_0001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt3 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw28,pw29,pw15] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private theorem check_000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half false true

private def pw30 := cornerPower qLo qHi (273435/1048576:ℚ) (1187913402737,1187913402757) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (775141/1048576:ℚ) (6194731418785,6194731418808) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (1322011/1048576:ℚ) (14437864037833,14437864037872) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw30,pw31,pw30,pw32]⟩

private def pw33 := cornerPower qLo qHi (889845/2097152:ℚ) (2569767448858,2569767448885) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (1207307/2097152:ℚ) (4167798089380,4167798089408) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw19,pw19,![pw33,pw33,pw34,pw34]⟩

private def gap2Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw35 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def pw36 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.1)

private def pw37 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def pw38 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.1)

private def shift_001 : Fin 3 → ℚ := ![(158731/1048576:ℚ), (585885/2097152:ℚ), (-388139/1048576:ℚ)]

private def mixed_001 : ℚ := (-359791/2097152:ℚ)

private def form_001 : CornerBilinear := cornerBilinearOf 0 shift_001 mixed_001

private theorem check_001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001) (cross:=mixed_001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001) (ps:=profiles) box_001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt5 pt6 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw35,pw36,pw37,pw38] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private theorem check_00 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 false check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def pw39 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw40 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt8 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw39,pw39,pw39,pw40]⟩

private def pw41 := cornerPower qLo qHi (28518009/33554432:ℚ) (7727748956745,7727748956761) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (5036423/33554432:ℚ) (494972410190,494972410203) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (38590855/33554432:ℚ) (12481360278237,12481360278258) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw0,pw19,![pw41,pw42,pw42,pw43]⟩

private def gap3Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw44 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw45 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw46 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw47 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_01 : Fin 3 → ℚ := ![(158731/1048576:ℚ), (2496727/16777216:ℚ), (-388139/1048576:ℚ)]

private def mixed_01 : ℚ := (-1376141/4194304:ℚ)

private def form_01 : CornerBilinear := cornerBilinearOf 0 shift_01 mixed_01

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01) (cross:=mixed_01)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01) (ps:=profiles) box_01 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt7 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw45,pw46,pw47] (by decide +kernel) (gx:=gap3Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half false false

private def box_100 : RayRectangle := box_10.half false false

private def box_1000 : RayRectangle := box_100.half true false

private def box_10000 : RayRectangle := box_1000.half true false

private def box_100000 : RayRectangle := box_10000.half false false

private def box_1000000 : RayRectangle := box_100000.half true false

private def pw48 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.1)

private def pw49 := cornerPower qLo qHi (5728767/33554432:ℚ) (607074717772,607074717786) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (35088895/33554432:ℚ) (10734446484331,10734446484339) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (32019969/33554432:ℚ) (9284944709590,9284944709598) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw0,pw48,![pw49,pw50,pw51,pw49]⟩

private def pw52 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw53 := cornerPower qLo qHi (5477539/33554432:ℚ) (565423589343,565423589356) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (30643363/33554432:ℚ) (8660264069490,8660264069501) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (28076893/33554432:ℚ) (7539153115585,7539153115602) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (2911069/33554432:ℚ) (207610563100,207610563108) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw52,pw19,![pw53,pw54,pw55,pw56]⟩

private def pw57 := cornerPower qLo qHi (8318135/33554432:ℚ) (1096352698214,1096352698233) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (29289655/33554432:ℚ) (8061776088417,8061776088432) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (29430601/33554432:ℚ) (8123350268796,8123350268810) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (70473/33554432:ℚ) (570036818,570036821) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw52,pw48,![pw57,pw58,pw59,pw60]⟩

private def gap4Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw45.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw61 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def gap5Cap : ℚ := 4*(pw61.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw61 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw62 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw63 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def pw64 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def shift_1000000 : Fin 3 → ℚ := ![(977889/4194304:ℚ), (1731597/4194304:ℚ), (-1123427/2097152:ℚ)]

private def mixed_1000000 : ℚ := (-126661/524288:ℚ)

private def form_1000000 : CornerBilinear := cornerBilinearOf 0 shift_1000000 mixed_1000000

private theorem check_1000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1000000) (cross:=mixed_1000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1000000) (ps:=profiles) box_1000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt10 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw62,pw63,pw64] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_1000001 : RayRectangle := box_100000.half true true

private def box_10000010 : RayRectangle := box_1000001.half false false

private def box_100000100 : RayRectangle := box_10000010.half true false

private def pw65 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw66 := cornerPower qLo qHi (3581871/16777216:ℚ) (865183779185,865183779203) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (17213359/16777216:ℚ) (10415150859126,10415150859132) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (16341073/16777216:ℚ) (9591114982378,9591114982384) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw0,pw65,![pw66,pw67,pw68,pw66]⟩

private def pw69 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw70 := cornerPower qLo qHi (6879051/33554432:ℚ) (811325168169,811325168186) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (32044875/33554432:ℚ) (9296394042149,9296394042157) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (30869685/33554432:ℚ) (8761860080805,8761860080816) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (2684747/33554432:ℚ) (182616236181,182616236189) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw69,pw48,![pw70,pw71,pw72,pw73]⟩

private def pw74 := cornerPower qLo qHi (8323825/33554432:ℚ) (1097541590354,1097541590374) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (31392497/33554432:ℚ) (8998217713661,8998217713671) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (31522063/33554432:ℚ) (9057151497313,9057151497322) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (4129521/33554432:ℚ) (361344569056,361344569067) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw69,pw65,![pw74,pw75,pw76,pw77]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw44.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw78 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def pw79 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap7Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw79.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw80 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def pw81 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def pw82 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_100000100 : Fin 3 → ℚ := ![(4872911/16777216:ℚ), (483233/1048576:ℚ), (-464791/1048576:ℚ)]

private def mixed_100000100 : ℚ := (-9799/131072:ℚ)

private def form_100000100 : CornerBilinear := cornerBilinearOf 0 shift_100000100 mixed_100000100

private theorem check_100000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100000100) (cross:=mixed_100000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100000100) (ps:=profiles) box_100000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt13 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw80,pw81,pw82] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_100000101 : RayRectangle := box_10000010.half true true

private def pw83 := cornerPower qLo qHi (8635997/33554432:ℚ) (1163493095821,1163493095840) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (33801821/33554432:ℚ) (10117107318554,10117107318558) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (33307043/33554432:ℚ) (9883396656636,9883396656640) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw83,pw84,pw85,pw83]⟩

private def pw86 := cornerPower qLo qHi (4906113/16777216:ℚ) (1424485394439,1424485394461) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (15391873/16777216:ℚ) (8723230544091,8723230544102) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (16065407/16777216:ℚ) (9335940320965,9335940320972) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (2808961/16777216:ℚ) (588563086280,588563086295) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw69,pw13,![pw86,pw87,pw88,pw89]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw64.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw64 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw90 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def pw91 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.1)

private def pw92 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_100000101 : Fin 3 → ℚ := ![(5137079/16777216:ℚ), (985507/2097152:ℚ), (-552847/1048576:ℚ)]

private def mixed_100000101 : ℚ := (-8073/65536:ℚ)

private def form_100000101 : CornerBilinear := cornerBilinearOf 0 shift_100000101 mixed_100000101

private theorem check_100000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100000101) (cross:=mixed_100000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100000101) (ps:=profiles) box_100000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt16 pt15 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw91,pw81,pw92] (by decide +kernel) (gx:=gap6Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_10000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10000010 :=
  adaptiveCornerCheck_split box_10000010 true check_100000100 check_100000101

private def box_10000011 : RayRectangle := box_1000001.half false true

private def pw93 := cornerPower qLo qHi (11252309/33554432:ℚ) (1769792011760,1769792011784) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (28029525/33554432:ℚ) (7519003667480,7519003667498) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (30690731/33554432:ℚ) (8681491381929,8681491381940) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (2863701/33554432:ℚ) (202281823818,202281823826) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw52,pw13,![pw93,pw94,pw95,pw96]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw45.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap10Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw79.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw97 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_10000011 : Fin 3 → ℚ := ![(2764745/16777216:ℚ), (659067/2097152:ℚ), (-105377/262144:ℚ)]

private def mixed_10000011 : ℚ := (-999/262144:ℚ)

private def form_10000011 : CornerBilinear := cornerBilinearOf 0 shift_10000011 mixed_10000011

private theorem check_10000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10000011) (cross:=mixed_10000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10000011) (ps:=profiles) box_10000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt17 pt12 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw97,pw63,pw63,pw64] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_1000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1000001 :=
  adaptiveCornerCheck_split box_1000001 false check_10000010 check_10000011

private theorem check_100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100000 :=
  adaptiveCornerCheck_split box_100000 true check_1000000 check_1000001

private def box_100001 : RayRectangle := box_10000.half false true

private def pw98 := cornerPower qLo qHi (7198539/16777216:ℚ) (2615562237892,2615562237919) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (11392843/16777216:ℚ) (5414859177713,5414859177738) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (13772981/16777216:ℚ) (7314446648140,7314446648158) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (1190069/16777216:ℚ) (150884248075,150884248082) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw98,pw99,pw100,pw101]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap12Cap : ℚ := 4*(pw48.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw48 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_100001 : Fin 3 → ℚ := ![(1577469/8388608:ℚ), (1479391/4194304:ℚ), (-1435017/2097152:ℚ)]

private def mixed_100001 : ℚ := (-13433/32768:ℚ)

private def form_100001 : CornerBilinear := cornerBilinearOf 0 shift_100001 mixed_100001

private theorem check_100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100001) (cross:=mixed_100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100001) (ps:=profiles) box_100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt18 pt5 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw35,pw29,pw29,pw92] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_10000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10000 :=
  adaptiveCornerCheck_split box_10000 false check_100000 check_100001

private def box_10001 : RayRectangle := box_1000.half true true

private def box_100010 : RayRectangle := box_10001.half false false

private def box_1000100 : RayRectangle := box_100010.half false false

private def box_10001000 : RayRectangle := box_1000100.half true false

private def box_100010000 : RayRectangle := box_10001000.half false false

private theorem check_100010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100010000 :=
  adaptiveCornerCheck_omitted (r:=box_100010000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(1339159542896,1339159542917),
    (3756064194031,3756064194101),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_100010001 : RayRectangle := box_10001000.half false true

private theorem check_100010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100010001 :=
  adaptiveCornerCheck_omitted (r:=box_100010001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(899171284973,899171284991),
    (2962962962958,2962962963027),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10001000 :=
  adaptiveCornerCheck_split box_10001000 false check_100010000 check_100010001

private def box_10001001 : RayRectangle := box_1000100.half true true

private theorem check_10001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10001001 :=
  adaptiveCornerCheck_omitted (r:=box_10001001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1000100 :=
  adaptiveCornerCheck_split box_1000100 true check_10001000 check_10001001

private def box_1000101 : RayRectangle := box_100010.half false true

private def box_10001010 : RayRectangle := box_1000101.half true false

private def pw102 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw103 := cornerPower qLo qHi (6538785/16777216:ℚ) (2245934812849,2245934812874) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (14927393/16777216:ℚ) (8309702103321,8309702103334) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (16529887/16777216:ℚ) (9767355031038,9767355031043) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (4441633/16777216:ℚ) (1216734275709,1216734275730) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw69,pw102,![pw103,pw104,pw105,pw106]⟩

private def pw107 := cornerPower qLo qHi (14342083/33554432:ℚ) (2599744398592,2599744398619) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (26924995/33554432:ℚ) (7054832097752,7054832097772) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (31795261/33554432:ℚ) (9181881719038,9181881719047) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (5953475/33554432:ℚ) (645246830312,645246830326) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw52,pw102,![pw107,pw108,pw109,pw110]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw27.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10001010 : Fin 3 → ℚ := ![(957117/16777216:ℚ), (305929/2097152:ℚ), (30399/1048576:ℚ)]

private def mixed_10001010 : ℚ := (87785/131072:ℚ)

private def form_10001010 : CornerBilinear := cornerBilinearOf 0 shift_10001010 mixed_10001010

private theorem check_10001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10001010) (cross:=mixed_10001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10001010) (ps:=profiles) box_10001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt20 pt18 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw35,pw29,pw81,pw92] (by decide +kernel) (gx:=gap9Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_10001011 : RayRectangle := box_1000101.half true true

private def box_100010110 : RayRectangle := box_10001011.half false false

private def box_1000101100 : RayRectangle := box_100010110.half true false

private def box_10001011000 : RayRectangle := box_1000101100.half false false

private theorem check_10001011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10001011000 :=
  adaptiveCornerCheck_omitted (r:=box_10001011000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7864698390614,7864698390629),
    (9248618931175,9248618931191),
    (9053944576526,9053944576545)⟩,⟨(2398568731244,2398568731270),
    (5634096291049,5634096291111),
    (6165745954114,6165745954171)⟩,⟨(1223172958066,1223172958086),
    (4110497302741,4110497302810),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_10001011001 : RayRectangle := box_1000101100.half false true

private def pw111 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (13436601/33554432:ℚ) (2344445052751,2344445052777) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (29165241/33554432:ℚ) (8007567947936,8007567947951) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (32700743/33554432:ℚ) (9599766507677,9599766507683) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (8193721/33554432:ℚ) (1070476256563,1070476256582) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw111,pw102,![pw112,pw113,pw114,pw115]⟩

private def pw116 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw117 := cornerPower qLo qHi (3755713/8388608:ℚ) (2798027928793,2798027928820) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (7163585/8388608:ℚ) (7786383537889,7786383537906) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (8302911/8388608:ℚ) (9838566646011,9838566646015) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (2444993/8388608:ℚ) (1417071010013,1417071010035) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw111,pw116,![pw117,pw118,pw119,pw120]⟩

private def pw121 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw122 := cornerPower qLo qHi (13585919/33554432:ℚ) (2385872572047,2385872572073) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (28265983/33554432:ℚ) (7619786501956,7619786501973) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (32551425/33554432:ℚ) (9530383449493,9530383449499) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (7294463/33554432:ℚ) (890339612106,890339612123) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw121,pw102,![pw122,pw123,pw124,pw125]⟩

private def pw126 := cornerPower qLo qHi (15300413/33554432:ℚ) (2880406017556,2880406017583) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (27883325/33554432:ℚ) (7456938576799,7456938576817) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (32934083/33554432:ℚ) (9708563223773,9708563223778) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (9008957/33554432:ℚ) (1244133377509,1244133377529) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw121,pw116,![pw126,pw127,pw128,pw129]⟩

private def pw130 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.1)

private def pw131 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def gap14Cap : ℚ := cornerBlendUpper qHi (-27/32:ℚ) (-13/16:ℚ) pw131.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-27/32:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw131 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw132 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap15Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (7/16:ℚ) pw132.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw132 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw133 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def shift_10001011001 : Fin 3 → ℚ := ![(29601901/16777216:ℚ), (286107/131072:ℚ), (-1000059/262144:ℚ)]

private def mixed_10001011001 : ℚ := (-128243/32768:ℚ)

private def form_10001011001 : CornerBilinear := cornerBilinearOf 0 shift_10001011001 mixed_10001011001

private theorem check_10001011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10001011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10001011001) (cross:=mixed_10001011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10001011001) (ps:=profiles) box_10001011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt23 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw133,pw44,pw81,pw90] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_1000101100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1000101100 :=
  adaptiveCornerCheck_split box_1000101100 false check_10001011000 check_10001011001

private def box_1000101101 : RayRectangle := box_100010110.half true true

private theorem check_1000101101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1000101101 :=
  adaptiveCornerCheck_omitted (r:=box_1000101101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(3009222285514,3009222285541),
    (6165745954114,6165745954171),
    (6666666666663,6666666666715)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100010110 :=
  adaptiveCornerCheck_split box_100010110 true check_1000101100 check_1000101101

private def box_100010111 : RayRectangle := box_10001011.half false true

private def pw134 := cornerPower qLo qHi (17000689/33554432:ℚ) (3403979478837,3403979478864) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (27486449/33554432:ℚ) (7289415557929,7289415557948) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (33330959/33554432:ℚ) (9894647080211,9894647080215) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (10709233/33554432:ℚ) (1636334299311,1636334299334) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw121,pw3,![pw134,pw135,pw136,pw137]⟩

private def pw138 := cornerPower qLo qHi (17512465/33554432:ℚ) (3567816018466,3567816018494) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (25901073/33554432:ℚ) (6634363775163,6634363775185) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (32819183/33554432:ℚ) (9654933592513,9654933592518) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (9123857/33554432:ℚ) (1269376649473,1269376649494) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw52,pw3,![pw138,pw139,pw140,pw141]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw45.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap17Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw132.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw132 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw142 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw143 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_100010111 : Fin 3 → ℚ := ![(-5925657/16777216:ℚ), (-27547/65536:ℚ), (929713/1048576:ℚ)]

private def mixed_100010111 : ℚ := (61097/32768:ℚ)

private def form_100010111 : CornerBilinear := cornerBilinearOf 0 shift_100010111 mixed_100010111

private theorem check_100010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100010111) (cross:=mixed_100010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100010111) (ps:=profiles) box_100010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt26 pt21 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw142,pw143,pw81,pw97] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_10001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10001011 :=
  adaptiveCornerCheck_split box_10001011 false check_100010110 check_100010111

private theorem check_1000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1000101 :=
  adaptiveCornerCheck_split box_1000101 true check_10001010 check_10001011

private theorem check_100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100010 :=
  adaptiveCornerCheck_split box_100010 false check_1000100 check_1000101

private def box_100011 : RayRectangle := box_10001.half false true

private def pw144 := cornerPower qLo qHi (2593245/4194304:ℚ) (4666958157567,4666958157594) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (3698211/4194304:ℚ) (8191301728767,8191301728781) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (496093/4194304:ℚ) (339301928986,339301928997) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw144,pw144,pw145,pw146]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw27.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw147 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def shift_100011 : Fin 3 → ℚ := ![(1308467/8388608:ℚ), (1138261/4194304:ℚ), (-1166015/2097152:ℚ)]

private def mixed_100011 : ℚ := (-44363/524288:ℚ)

private def form_100011 : CornerBilinear := cornerBilinearOf 0 shift_100011 mixed_100011

private theorem check_100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100011) (cross:=mixed_100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100011) (ps:=profiles) box_100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt27 pt19 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw147,pw143,pw81,pw92] (by decide +kernel) (gx:=gap11Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_10001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10001 :=
  adaptiveCornerCheck_split box_10001 false check_100010 check_100011

private theorem check_1000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_split box_1000 true check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def box_100100 : RayRectangle := box_10010.half true false

private def box_1001000 : RayRectangle := box_100100.half false false

private def box_10010000 : RayRectangle := box_1001000.half true false

private theorem check_10010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010000 :=
  adaptiveCornerCheck_omitted (r:=box_10010000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩,⟨(3333333333331,3333333333358),
    (5634096291049,5634096291111),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_10010001 : RayRectangle := box_1001000.half true true

private theorem check_10010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010001 :=
  adaptiveCornerCheck_omitted (r:=box_10010001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001000 :=
  adaptiveCornerCheck_split box_1001000 true check_10010000 check_10010001

private def box_1001001 : RayRectangle := box_100100.half false true

private def box_10010010 : RayRectangle := box_1001001.half true false

private def box_100100100 : RayRectangle := box_10010010.half false false

private theorem check_100100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100100100 :=
  adaptiveCornerCheck_omitted (r:=box_100100100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩,⟨(2398568731244,2398568731270),
    (5064145854069,5064145854135),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_100100101 : RayRectangle := box_10010010.half false true

private def box_1001001010 : RayRectangle := box_100100101.half true false

private def box_10010010100 : RayRectangle := box_1001001010.half false false

private theorem check_10010010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010010100 :=
  adaptiveCornerCheck_omitted (r:=box_10010010100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6977617654195,6977617654214),
    (8856253776909,8856253776931),
    (8655380965571,8655380965596)⟩,⟨(3669518874201,3669518874229),
    (6666666666663,6666666666715),
    (7142184228789,7142184228836)⟩,⟨(1709780940572,1709780940595),
    (4761456152524,4761456152591),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_10010010101 : RayRectangle := box_1001001010.half false true

private def pw148 := cornerPower qLo qHi (25/32:ℚ) (6762016379352,6762016379372) (HlawkaLower.criticalCornerPowers.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw149 := cornerPower qLo qHi (4306899/8388608:ℚ) (3476269151580,3476269151607) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (6666195/8388608:ℚ) (6947073638284,6947073638304) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (8276013/8388608:ℚ) (9788097198789,9788097198793) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (2471891/8388608:ℚ) (1441859269385,1441859269407) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw148,pw3,![pw149,pw150,pw151,pw152]⟩

private def pw153 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.1)

private def pw154 := cornerPower qLo qHi (19007921/33554432:ℚ) (4062627904929,4062627904957) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (26347953/33554432:ℚ) (6816699732386,6816699732407) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (33420879/33554432:ℚ) (9936988967106,9936988967109) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (11667889/33554432:ℚ) (1874504135106,1874504135130) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw148,pw153,![pw154,pw155,pw156,pw157]⟩

private def pw158 := cornerPower qLo qHi (19318163/33554432:ℚ) (4168225901907,4168225901935) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (25609619/33554432:ℚ) (6516430434411,6516430434433) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (33110637/33554432:ℚ) (9791183349667,9791183349672) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (10929555/33554432:ℚ) (1690011345297,1690011345320) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw52,pw153,![pw158,pw159,pw160,pw161]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (-25/32:ℚ) (-3/4:ℚ) pw45.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-25/32:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap20Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (9/16:ℚ) pw14.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((9/16:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010010101 : Fin 3 → ℚ := ![(11745095/16777216:ℚ), (442403/524288:ℚ), (-683037/524288:ℚ)]

private def mixed_10010010101 : ℚ := (-25373/32768:ℚ)

private def form_10010010101 : CornerBilinear := cornerBilinearOf 0 shift_10010010101 mixed_10010010101

private theorem check_10010010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010010101) (cross:=mixed_10010010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010010101) (ps:=profiles) box_10010010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt30 pt27 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw131,pw81,pw132] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_1001001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001001010 :=
  adaptiveCornerCheck_split box_1001001010 false check_10010010100 check_10010010101

private def box_1001001011 : RayRectangle := box_100100101.half true true

private theorem check_1001001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001001011 :=
  adaptiveCornerCheck_omitted (r:=box_1001001011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(4376936354876,4376936354903),
    (7142184228789,7142184228836),
    (7596218781107,7596218781148)⟩,⟨(2112786109142,2112786109167),
    (5064145854069,5064145854135),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100100101 :=
  adaptiveCornerCheck_split box_100100101 true check_1001001010 check_1001001011

private theorem check_10010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010010 :=
  adaptiveCornerCheck_split box_10010010 false check_100100100 check_100100101

private def box_10010011 : RayRectangle := box_1001001.half true true

private def box_100100110 : RayRectangle := box_10010011.half false false

private theorem check_100100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100100110 :=
  adaptiveCornerCheck_omitted (r:=box_100100110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(3669518874201,3669518874229),
    (6165745954114,6165745954171),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_100100111 : RayRectangle := box_10010011.half false true

private theorem check_100100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100100111 :=
  adaptiveCornerCheck_omitted (r:=box_100100111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(3009222285514,3009222285541),
    (5634096291049,5634096291111),
    (7142184228789,7142184228836)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010011 :=
  adaptiveCornerCheck_split box_10010011 false check_100100110 check_100100111

private theorem check_1001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001001 :=
  adaptiveCornerCheck_split box_1001001 true check_10010010 check_10010011

private theorem check_100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100100 :=
  adaptiveCornerCheck_split box_100100 false check_1001000 check_1001001

private def box_100101 : RayRectangle := box_10010.half true true

private def box_1001010 : RayRectangle := box_100101.half false false

private def box_10010100 : RayRectangle := box_1001010.half true false

private theorem check_10010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010100 :=
  adaptiveCornerCheck_omitted (r:=box_10010100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_10010101 : RayRectangle := box_1001010.half true true

private def box_100101010 : RayRectangle := box_10010101.half false false

private def box_1001010100 : RayRectangle := box_100101010.half true false

private theorem check_1001010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010100 :=
  adaptiveCornerCheck_omitted (r:=box_1001010100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(8555388077909,8555388077921),
    (9248618931175,9248618931191),
    (9629511313651,9629511313660)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_1001010101 : RayRectangle := box_100101010.half true true

private def box_10010101010 : RayRectangle := box_1001010101.half false false

private def box_100101010100 : RayRectangle := box_10010101010.half true false

private theorem check_100101010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010100 :=
  adaptiveCornerCheck_omitted (r:=box_100101010100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(9267301907931,9267301907939),
    (9629511313651,9629511313660),
    (9815995952123,9815995952130)⟩,⟨(9027666856548,9027666856557),
    (9440428223900,9440428223913),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_100101010101 : RayRectangle := box_10010101010.half true true

private def box_1001010101010 : RayRectangle := box_100101010101.half false false

private def pw162 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (4024255/4194304:ℚ) (9365074370163,9365074370170) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (4155327/4194304:ℚ) (9853112798153,9853112798157) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (4233281/4194304:ℚ) (10147687857658,10147687857662) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw0,pw162,![pw163,pw164,pw165,pw163]⟩

private def pw166 := cornerPower qLo qHi (32975059/33554432:ℚ) (9727715302750,9727715302755) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (34133805/33554432:ℚ) (10275048901153,10275048901158) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw166,pw166,pw167,pw166]⟩

private def pw168 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (32326711/33554432:ℚ) (9426316966181,9426316966188) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (32850999/33554432:ℚ) (9669772748541,9669772748547) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (33733577/33554432:ℚ) (10084752190332,10084752190336) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (31802423/33554432:ℚ) (9185160038096,9185160038104) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw168,pw162,![pw169,pw170,pw171,pw172]⟩

private def pw173 := cornerPower qLo qHi (8291477/8388608:ℚ) (9817101016186,9817101016190) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (8160405/8388608:ℚ) (9572271823987,9572271823993) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (8485739/8388608:ℚ) (10184142025765,10184142025769) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw168,pw0,![pw173,pw174,pw175,pw174]⟩

private def pw176 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.1)

private def pw177 := cornerPower (2-qHi) (2-qLo) (64/63:ℚ) (10065575659940,10065575659944) (by decide +kernel)

private def gap21Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-63/64:ℚ) pw177.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-63/64:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw177 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap22Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (1:ℚ) pw63.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((1:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw63 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010101010 : Fin 3 → ℚ := ![(115728973/16777216:ℚ), (1932991/262144:ℚ), (-3980123/524288:ℚ)]

private def mixed_1001010101010 : ℚ := (-29089/4096:ℚ)

private def form_1001010101010 : CornerBilinear := cornerBilinearOf 0 shift_1001010101010 mixed_1001010101010

private theorem check_1001010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101010) (cross:=mixed_1001010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101010) (ps:=profiles) box_1001010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt33 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw81,pw91,pw81] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_1001010101011 : RayRectangle := box_100101010101.half false true

private theorem check_1001010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101011 :=
  adaptiveCornerCheck_omitted (r:=box_1001010101011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9631079216065,9631079216070),
    (9908301040253,9908301040258),
    (9815995952123,9815995952130)⟩,⟨(9753483836499,9753483836504),
    (9815995952123,9815995952130),
    (10000000000000,10000000000000)⟩,⟨(9387986332496,9387986332503),
    (9629511313651,9629511313660),
    (9908301040253,9908301040258)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100101010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101 :=
  adaptiveCornerCheck_split box_100101010101 false check_1001010101010 check_1001010101011

private theorem check_10010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010 :=
  adaptiveCornerCheck_split box_10010101010 true check_100101010100 check_100101010101

private def box_10010101011 : RayRectangle := box_1001010101.half false true

private theorem check_10010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101011 :=
  adaptiveCornerCheck_omitted (r:=box_10010101011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(9509246078619,9509246078626),
    (9629511313651,9629511313660),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9248618931175,9248618931191),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1001010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101 :=
  adaptiveCornerCheck_split box_1001010101 false check_10010101010 check_10010101011

private theorem check_100101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010 :=
  adaptiveCornerCheck_split box_100101010 true check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half false true

private theorem check_100101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101011 :=
  adaptiveCornerCheck_omitted (r:=box_100101011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(9027666856548,9027666856557),
    (9248618931175,9248618931191),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101 :=
  adaptiveCornerCheck_split box_10010101 false check_100101010 check_100101011

private theorem check_1001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010 :=
  adaptiveCornerCheck_split box_1001010 true check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half false true

private def box_10010110 : RayRectangle := box_1001011.half true false

private theorem check_10010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010110 :=
  adaptiveCornerCheck_omitted (r:=box_10010110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_10010111 : RayRectangle := box_1001011.half true true

private theorem check_10010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010111 :=
  adaptiveCornerCheck_omitted (r:=box_10010111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(9027666856548,9027666856557),
    (9248618931175,9248618931191),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001011 :=
  adaptiveCornerCheck_split box_1001011 true check_10010110 check_10010111

private theorem check_100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101 :=
  adaptiveCornerCheck_split box_100101 false check_1001010 check_1001011

private theorem check_10010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010 :=
  adaptiveCornerCheck_split box_10010 true check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half false true

private def box_100110 : RayRectangle := box_10011.half true false

private def box_1001100 : RayRectangle := box_100110.half false false

private def box_10011000 : RayRectangle := box_1001100.half true false

private def box_100110000 : RayRectangle := box_10011000.half false false

private def box_1001100000 : RayRectangle := box_100110000.half true false

private def pw178 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw179 := cornerPower qLo qHi (9151385/16777216:ℚ) (3826356724545,3826356724573) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (12297113/16777216:ℚ) (6111700150465,6111700150488) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (16014439/16777216:ℚ) (9289039594541,9289039594548) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (3908505/16777216:ℚ) (993526844530,993526844549) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw178,pw3,![pw179,pw180,pw181,pw182]⟩

private def pw183 := cornerPower qLo qHi (19922487/33554432:ℚ) (4376777226000,4376777226027) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (24116791/33554432:ℚ) (5924725573507,5924725573531) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (32506313/33554432:ℚ) (9509457973984,9509457973990) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (9436727/33554432:ℚ) (1339056760453,1339056760474) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw178,pw153,![pw183,pw184,pw185,pw186]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-11/16:ℚ) pw17.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001100000 : Fin 3 → ℚ := ![(-13627501/16777216:ℚ), (-1229577/1048576:ℚ), (737325/524288:ℚ)]

private def mixed_1001100000 : ℚ := (185981/65536:ℚ)

private def form_1001100000 : CornerBilinear := cornerBilinearOf 0 shift_1001100000 mixed_1001100000

private theorem check_1001100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001100000) (cross:=mixed_1001100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001100000) (ps:=profiles) box_1001100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt31 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw37,pw81,pw97] (by decide +kernel) (gx:=gap23Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_1001100001 : RayRectangle := box_100110000.half true true

private def pw187 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw188 := cornerPower qLo qHi (10521025/16777216:ℚ) (4772968607287,4772968607314) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (12618177/16777216:ℚ) (6366536590565,6366536590587) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (16741951/16777216:ℚ) (9966705244733,9966705244736) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (6326721/16777216:ℚ) (2131586986123,2131586986148) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw52,pw187,![pw188,pw189,pw190,pw191]⟩

private def pw192 := cornerPower qLo qHi (5388947/8388608:ℚ) (4958980676432,4958980676458) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (5913235/8388608:ℚ) (5745132481545,5745132481569) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (8242541/8388608:ℚ) (9725426659497,9725426659502) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (2767507/8388608:ℚ) (1724567516966,1724567516990) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw178,pw187,![pw192,pw193,pw194,pw195]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (9/16:ℚ) (5/8:ℚ) pw15.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((9/16:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw196 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def pw197 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_1001100001 : Fin 3 → ℚ := ![(-1015285/4194304:ℚ), (-185511/524288:ℚ), (411721/1048576:ℚ)]

private def mixed_1001100001 : ℚ := (45293/32768:ℚ)

private def form_1001100001 : CornerBilinear := cornerBilinearOf 0 shift_1001100001 mixed_1001100001

private theorem check_1001100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001100001) (cross:=mixed_1001100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001100001) (ps:=profiles) box_1001100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt38 pt37 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw196,pw37,pw81,pw197] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_100110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100110000 :=
  adaptiveCornerCheck_split box_100110000 true check_1001100000 check_1001100001

private def box_100110001 : RayRectangle := box_10011000.half false true

private def pw198 := cornerPower qLo qHi (1194043/2097152:ℚ) (4095457416479,4095457416507) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (1456187/2097152:ℚ) (5609468541654,5609468541679) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (1951685/2097152:ℚ) (8923129133927,8923129133937) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (407611/2097152:ℚ) (745560713390,745560713406) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw187,pw3,![pw198,pw199,pw200,pw201]⟩

private def pw202 := cornerPower qLo qHi (22377569/33554432:ℚ) (5261947051030,5261947051056) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (32148383/33554432:ℚ) (9344032618046,9344032618053) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (9794657/33554432:ℚ) (1420444951860,1420444951882) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw187,pw187,![pw202,pw202,pw203,pw204]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-5/8:ℚ) pw147.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw147 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap26Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw14.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100110001 : Fin 3 → ℚ := ![(55303/262144:ℚ), (163055/524288:ℚ), (-1374359/2097152:ℚ)]

private def mixed_100110001 : ℚ := (-19863/131072:ℚ)

private def form_100110001 : CornerBilinear := cornerBilinearOf 0 shift_100110001 mixed_100110001

private theorem check_100110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110001) (cross:=mixed_100110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110001) (ps:=profiles) box_100110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt39 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw45,pw81,pw97] (by decide +kernel) (gx:=gap25Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_10011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10011000 :=
  adaptiveCornerCheck_split box_10011000 false check_100110000 check_100110001

private def box_10011001 : RayRectangle := box_1001100.half true true

private def box_100110010 : RayRectangle := box_10011001.half false false

private def box_1001100100 : RayRectangle := box_100110010.half true false

private def box_10011001000 : RayRectangle := box_1001100100.half false false

private theorem check_10011001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10011001000 :=
  adaptiveCornerCheck_omitted (r:=box_10011001000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6130344405266,6130344405289),
    (8451144436577,8451144436606),
    (8243344026051,8243344026083)⟩,⟨(5129342821721,5129342821747),
    (7596218781107,7596218781148),
    (8031758343689,8031758343724)⟩,⟨(2254005459782,2254005459808),
    (5354505562457,5354505562521),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_10011001001 : RayRectangle := box_1001100100.half false true

private def box_100110010010 : RayRectangle := box_10011001001.half true false

private theorem check_100110010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100110010010 :=
  adaptiveCornerCheck_omitted (r:=box_100110010010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5722058739749,5722058739773),
    (8243344026051,8243344026083),
    (8031758343689,8031758343724)⟩,⟨(4937128221282,4937128221309),
    (7596218781107,7596218781148),
    (7816141442623,7816141442661)⟩,⟨(1840611287094,1840611287117),
    (5064145854069,5064145854135),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_100110010011 : RayRectangle := box_10011001001.half true true

private theorem check_100110010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100110010011 :=
  adaptiveCornerCheck_omitted (r:=box_100110010011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5722058739749,5722058739773),
    (8243344026051,8243344026083),
    (8031758343689,8031758343724)⟩,⟨(5324253436601,5324253436627),
    (7816141442623,7816141442661),
    (8031758343689,8031758343724)⟩,⟨(2112786109142,2112786109167),
    (5354505562457,5354505562521),
    (5904169184603,5904169184663)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10011001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10011001001 :=
  adaptiveCornerCheck_split box_10011001001 true check_100110010010 check_100110010011

private theorem check_1001100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001100100 :=
  adaptiveCornerCheck_split box_1001100100 false check_10011001000 check_10011001001

private def box_1001100101 : RayRectangle := box_100110010.half true true

private theorem check_1001100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001100101 :=
  adaptiveCornerCheck_omitted (r:=box_1001100101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5924903518724,5924903518747),
    (8451144436577,8451144436606),
    (8031758343689,8031758343724)⟩,⟨(5924903518724,5924903518747),
    (8031758343689,8031758343724),
    (8451144436577,8451144436606)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100110010 :=
  adaptiveCornerCheck_split box_100110010 true check_1001100100 check_1001100101

private def box_100110011 : RayRectangle := box_10011001.half false true

private def box_1001100110 : RayRectangle := box_100110011.half true false

private def pw205 := cornerPower qLo qHi (23502499/33554432:ℚ) (5687324108900,5687324108924) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (33120605/33554432:ℚ) (9795855673174,9795855673178) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (13016739/33554432:ℚ) (2229399119749,2229399119775) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw178,pw178,![pw205,pw205,pw206,pw207]⟩

private def pw208 := cornerPower qLo qHi (23843447/33554432:ℚ) (5818645725363,5818645725387) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (21746295/33554432:ℚ) (5028623799745,5028623799772) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (32779657/33554432:ℚ) (9636510168398,9636510168403) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (11260535/33554432:ℚ) (1771843084763,1771843084786) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw187,pw178,![pw208,pw209,pw210,pw211]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (11/16:ℚ) pw147.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw147 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw212 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def shift_1001100110 : Fin 3 → ℚ := ![(-47242683/16777216:ℚ), (-4581535/1048576:ℚ), (1097757/262144:ℚ)]

private def mixed_1001100110 : ℚ := (480833/65536:ℚ)

private def form_1001100110 : CornerBilinear := cornerBilinearOf 0 shift_1001100110 mixed_1001100110

private theorem check_1001100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001100110) (cross:=mixed_1001100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001100110) (ps:=profiles) box_1001100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt42 pt41 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw212,pw212,pw81,pw197] (by decide +kernel) (gx:=gap25Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_1001100111 : RayRectangle := box_100110011.half true true

private def box_10011001110 : RayRectangle := box_1001100111.half false false

private theorem check_10011001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10011001110 :=
  adaptiveCornerCheck_omitted (r:=box_10011001110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5324253436601,5324253436627),
    (8031758343689,8031758343724),
    (7816141442623,7816141442661)⟩,⟨(5924903518724,5924903518747),
    (8031758343689,8031758343724),
    (8451144436577,8451144436606)⟩,⟨(2254005459782,2254005459808),
    (5354505562457,5354505562521),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_10011001111 : RayRectangle := box_1001100111.half false true

private theorem check_10011001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10011001111 :=
  adaptiveCornerCheck_omitted (r:=box_10011001111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4937128221282,4937128221309),
    (7816141442623,7816141442661),
    (7596218781107,7596218781148)⟩,⟨(5924903518724,5924903518747),
    (8031758343689,8031758343724),
    (8451144436577,8451144436606)⟩,⟨(1974967839573,1974967839597),
    (5064145854069,5064145854135),
    (5904169184603,5904169184663)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1001100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001100111 :=
  adaptiveCornerCheck_split box_1001100111 false check_10011001110 check_10011001111

private theorem check_100110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100110011 :=
  adaptiveCornerCheck_split box_100110011 true check_1001100110 check_1001100111

private theorem check_10011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10011001 :=
  adaptiveCornerCheck_split box_10011001 false check_100110010 check_100110011

private theorem check_1001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001100 :=
  adaptiveCornerCheck_split box_1001100 true check_10011000 check_10011001

private def box_1001101 : RayRectangle := box_100110.half false true

private def box_10011010 : RayRectangle := box_1001101.half true false

private def pw213 := cornerPower qLo qHi (369993/524288:ℚ) (5755380839647,5755380839672) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (304457/524288:ℚ) (4225510493111,4225510493138) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (481975/524288:ℚ) (8751387263788,8751387263799) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (107849/524288:ℚ) (815682204702,815682204719) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw3,pw187,![pw213,pw214,pw215,pw216]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10011010 : Fin 3 → ℚ := ![(-528511/2097152:ℚ), (-225319/524288:ℚ), (130179/524288:ℚ)]

private def mixed_10011010 : ℚ := (339289/262144:ℚ)

private def form_10011010 : CornerBilinear := cornerBilinearOf 0 shift_10011010 mixed_10011010

private theorem check_10011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011010) (cross:=mixed_10011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011010) (ps:=profiles) box_10011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt41 pt28 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw212,pw212,pw63,pw90] (by decide +kernel) (gx:=gap28Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_10011011 : RayRectangle := box_1001101.half true true

private def pw217 := cornerPower qLo qHi (6405597/8388608:ℚ) (6521580892403,6521580892425) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (5357021/8388608:ℚ) (4912497242464,4912497242491) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (8274467/8388608:ℚ) (9785199309027,9785199309031) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (3259869/8388608:ℚ) (2235574440912,2235574440938) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw187,pw52,![pw217,pw218,pw219,pw220]⟩

private def pw221 := cornerPower qLo qHi (26666595/33554432:ℚ) (6947823132291,6947823132311) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (18277987/33554432:ℚ) (3818148118000,3818148118028) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (32053661/33554432:ℚ) (9300434224401,9300434224409) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (9889379/33554432:ℚ) (1442278789224,1442278789245) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw3,pw52,![pw221,pw222,pw223,pw224]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw147.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw147 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10011011 : Fin 3 → ℚ := ![(-2330573/16777216:ℚ), (-493711/2097152:ℚ), (141213/2097152:ℚ)]

private def mixed_10011011 : ℚ := (16111/16384:ℚ)

private def form_10011011 : CornerBilinear := cornerBilinearOf 0 shift_10011011 mixed_10011011

private theorem check_10011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10011011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011011) (cross:=mixed_10011011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011011) (ps:=profiles) box_10011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt45 pt44 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw131,pw17,pw81,pw197] (by decide +kernel) (gx:=gap28Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private theorem check_1001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001101 :=
  adaptiveCornerCheck_split box_1001101 true check_10011010 check_10011011

private theorem check_100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100110 :=
  adaptiveCornerCheck_split box_100110 false check_1001100 check_1001101

private def box_100111 : RayRectangle := box_10011.half true true

private def box_1001110 : RayRectangle := box_100111.half false false

private def box_10011100 : RayRectangle := box_1001110.half true false

private theorem check_10011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10011100 :=
  adaptiveCornerCheck_omitted (r:=box_10011100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩,⟨(3333333333331,3333333333358),
    (5634096291049,5634096291111),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_10011101 : RayRectangle := box_1001110.half true true

private theorem check_10011101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10011101 :=
  adaptiveCornerCheck_omitted (r:=box_10011101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(9027666856548,9027666856557),
    (9248618931175,9248618931191),
    (10000000000000,10000000000000)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001110 :=
  adaptiveCornerCheck_split box_1001110 true check_10011100 check_10011101

private def box_1001111 : RayRectangle := box_100111.half false true

private def box_10011110 : RayRectangle := box_1001111.half true false

private def box_100111100 : RayRectangle := box_10011110.half false false

private theorem check_100111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100111100 :=
  adaptiveCornerCheck_omitted (r:=box_100111100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4376936354876,4376936354903),
    (7596218781107,7596218781148),
    (7142184228789,7142184228836)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩,⟨(2398568731244,2398568731270),
    (5064145854069,5064145854135),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_100111101 : RayRectangle := box_10011110.half false true

private def box_1001111010 : RayRectangle := box_100111101.half true false

private def pw225 := cornerPower qLo qHi (25987069/33554432:ℚ) (6669309987215,6669309987236) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (19695613/33554432:ℚ) (4298043032640,4298043032668) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (32733187/33554432:ℚ) (9614866698093,9614866698099) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (11307005/33554432:ℚ) (1783446383704,1783446383728) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw153,pw52,![pw225,pw226,pw227,pw228]⟩

private def pw229 := cornerPower qLo qHi (27788013/33554432:ℚ) (7416578873884,7416578873901) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (19399405/33554432:ℚ) (4196043432420,4196043432447) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (33029395/33554432:ℚ) (9753133288712,9753133288716) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (13107949/33554432:ℚ) (2254209611531,2254209611557) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw153,pw121,![pw229,pw230,pw231,pw232]⟩

private def pw233 := cornerPower qLo qHi (28455705/33554432:ℚ) (7701007131783,7701007131799) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (17969945/33554432:ℚ) (3716663024948,3716663024976) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (32361703/33554432:ℚ) (9442494254628,9442494254634) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (11678489/33554432:ℚ) (1877203952172,1877203952196) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw3,pw121,![pw233,pw234,pw235,pw236]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (-9/16:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((-9/16:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap31Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) pw45.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001111010 : Fin 3 → ℚ := ![(5007669/16777216:ℚ), (113521/524288:ℚ), (-322931/524288:ℚ)]

private def mixed_1001111010 : ℚ := (5917/32768:ℚ)

private def form_1001111010 : CornerBilinear := cornerBilinearOf 0 shift_1001111010 mixed_1001111010

private theorem check_1001111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001111010) (cross:=mixed_1001111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001111010) (ps:=profiles) box_1001111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt48 pt46 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw46,pw81,pw197] (by decide +kernel) (gx:=gap30Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_1001111011 : RayRectangle := box_100111101.half true true

private theorem check_1001111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001111011 :=
  adaptiveCornerCheck_omitted (r:=box_1001111011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3669518874201,3669518874229),
    (7142184228789,7142184228836),
    (6666666666663,6666666666715)⟩,⟨(7639265736443,7639265736460),
    (8856253776909,8856253776931),
    (9248618931175,9248618931191)⟩,⟨(2112786109142,2112786109167),
    (5064145854069,5064145854135),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100111101 :=
  adaptiveCornerCheck_split box_100111101 true check_1001111010 check_1001111011

private theorem check_10011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10011110 :=
  adaptiveCornerCheck_split box_10011110 false check_100111100 check_100111101

private def box_10011111 : RayRectangle := box_1001111.half true true

private theorem check_10011111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10011111 :=
  adaptiveCornerCheck_omitted (r:=box_10011111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(9027666856548,9027666856557),
    (9248618931175,9248618931191),
    (10000000000000,10000000000000)⟩,⟨(3333333333331,3333333333358),
    (5634096291049,5634096291111),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001111 :=
  adaptiveCornerCheck_split box_1001111 true check_10011110 check_10011111

private theorem check_100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100111 :=
  adaptiveCornerCheck_split box_100111 false check_1001110 check_1001111

private theorem check_10011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10011 :=
  adaptiveCornerCheck_split box_10011 true check_100110 check_100111

private theorem check_1001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001 :=
  adaptiveCornerCheck_split box_1001 false check_10010 check_10011

private theorem check_100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half true false

private def box_10100 : RayRectangle := box_1010.half true false

private def pw237 := cornerPower qLo qHi (20258811/33554432:ℚ) (4494462430181,4494462430208) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (11870203/33554432:ℚ) (1926280404060,1926280404085) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (21684229/33554432:ℚ) (5005895141978,5005895142004) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (13295621/33554432:ℚ) (2305577214829,2305577214855) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw19,pw13,![pw237,pw238,pw239,pw240]⟩

private def shift_10100 : Fin 3 → ℚ := ![(158731/1048576:ℚ), (585885/2097152:ℚ), (-1826987/4194304:ℚ)]

private def mixed_10100 : ℚ := (183335/2097152:ℚ)

private def form_10100 : CornerBilinear := cornerBilinearOf 0 shift_10100 mixed_10100

private theorem check_10100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100) (cross:=mixed_10100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100) (ps:=profiles) box_10100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt19 pt7 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw147,pw45,pw143,pw46] (by decide +kernel) (gx:=gap1Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_10101 : RayRectangle := box_1010.half true true

private def box_101010 : RayRectangle := box_10101.half false false

private def pw241 := cornerPower qLo qHi (8802831/16777216:ℚ) (3597956560506,3597956560534) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (12168689/16777216:ℚ) (6010846053713,6010846053736) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (3780081/16777216:ℚ) (942285456758,942285456776) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw241,pw241,pw242,pw243]⟩

private def pw244 := cornerPower qLo qHi (11769581/16777216:ℚ) (5701392323647,5701392323671) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (7575277/16777216:ℚ) (2835819374405,2835819374432) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (13396243/16777216:ℚ) (6999881881100,6999881881120) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (813331/16777216:ℚ) (82535724366,82535724371) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw244,pw245,pw246,pw247]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw27.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101010 : Fin 3 → ℚ := ![(11571/131072:ℚ), (285169/2097152:ℚ), (-661907/2097152:ℚ)]

private def mixed_101010 : ℚ := (207691/524288:ℚ)

private def form_101010 : CornerBilinear := cornerBilinearOf 0 shift_101010 mixed_101010

private theorem check_101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010) (cross:=mixed_101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010) (ps:=profiles) box_101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt28 pt51 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw212,pw17,pw18,pw27] (by decide +kernel) (gx:=gap32Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_101011 : RayRectangle := box_10101.half false true

private def pw248 := cornerPower qLo qHi (3310577/4194304:ℚ) (6872824570986,6872824571006) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (1213425/4194304:ℚ) (1400440808244,1400440808266) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (2980879/4194304:ℚ) (5820032417727,5820032417751) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (883727/4194304:ℚ) (847273532575,847273532592) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw19,pw3,![pw248,pw249,pw250,pw251]⟩

private def gap33Cap : ℚ := 4*(pw48.cert.values.hi)

private theorem gap33 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_uniform pw48 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_101011 : Fin 3 → ℚ := ![(1372105/8388608:ℚ), (458365/1048576:ℚ), (-2031501/4194304:ℚ)]

private def mixed_101011 : ℚ := (-292305/1048576:ℚ)

private def form_101011 : CornerBilinear := cornerBilinearOf 0 shift_101011 mixed_101011

private theorem check_101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101011) (cross:=mixed_101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101011) (ps:=profiles) box_101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt52 pt50 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw131,pw142,pw131,pw197] (by decide +kernel) (gx:=gap33Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_10101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10101 :=
  adaptiveCornerCheck_split box_10101 false check_101010 check_101011

private theorem check_1010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_split box_1010 true check_10100 check_10101

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half false false

private def box_101100 : RayRectangle := box_10110.half true false

private def pw252 := cornerPower qLo qHi (14773591/16777216:ℚ) (8174410810287,8174410810301) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (6384983/16777216:ℚ) (2162782736944,2162782736969) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (14586537/16777216:ℚ) (8010976863886,8010976863901) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (2190679/16777216:ℚ) (396889336491,396889336503) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw13,pw52,![pw252,pw253,pw254,pw255]⟩

private def gap34Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101100 : Fin 3 → ℚ := ![(1317831/8388608:ℚ), (24623/65536:ℚ), (-1901101/4194304:ℚ)]

private def mixed_101100 : ℚ := (-87385/1048576:ℚ)

private def form_101100 : CornerBilinear := cornerBilinearOf 0 shift_101100 mixed_101100

private theorem check_101100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101100) (cross:=mixed_101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101100) (ps:=profiles) box_101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt46 pt52 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw147,pw63,pw90] (by decide +kernel) (gx:=gap32Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private def box_101101 : RayRectangle := box_10110.half true true

private def box_1011010 : RayRectangle := box_101101.half false false

private def box_10110100 : RayRectangle := box_1011010.half true false

private def pw256 := cornerPower qLo qHi (30000183/33554432:ℚ) (8373935914961,8373935914974) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (17417271/33554432:ℚ) (3537126349921,3537126349949) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (32914377/33554432:ℚ) (9699357650467,9699357650472) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (13222967/33554432:ℚ) (2285640464689,2285640464715) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw3,pw69,![pw256,pw257,pw258,pw259]⟩

private def pw260 := cornerPower qLo qHi (28071475/33554432:ℚ) (7536847393305,7536847393323) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (15488563/33554432:ℚ) (2936747768542,2936747768569) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (30648781/33554432:ℚ) (8662691099569,8662691099580) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (7099955/33554432:ℚ) (853005506538,853005506555) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw102,pw52,![pw260,pw261,pw262,pw263]⟩

private def pw264 := cornerPower qLo qHi (31404523/33554432:ℚ) (9003681824266,9003681824275) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (14627307/33554432:ℚ) (2682164933697,2682164933724) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (31510037/33554432:ℚ) (9051675430672,9051675430681) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (10433003/33554432:ℚ) (1569944278284,1569944278306) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw102,pw69,![pw264,pw265,pw266,pw267]⟩

private def gap35Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw132.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw132 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap36Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw45.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10110100 : Fin 3 → ℚ := ![(4479669/16777216:ℚ), (86129/262144:ℚ), (-308569/524288:ℚ)]

private def mixed_10110100 : ℚ := (135/65536:ℚ)

private def form_10110100 : CornerBilinear := cornerBilinearOf 0 shift_10110100 mixed_10110100

private theorem check_10110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10110100) (cross:=mixed_10110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10110100) (ps:=profiles) box_10110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt55 pt56 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw15,pw81,pw197] (by decide +kernel) (gx:=gap35Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private def box_10110101 : RayRectangle := box_1011010.half true true

private theorem check_10110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10110101 :=
  adaptiveCornerCheck_omitted (r:=box_10110101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(9027666856548,9027666856557),
    (9248618931175,9248618931191),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1011010 :=
  adaptiveCornerCheck_split box_1011010 true check_10110100 check_10110101

private def box_1011011 : RayRectangle := box_101101.half false true

private def pw268 := cornerPower qLo qHi (4321307/4194304:ℚ) (10484157398395,10484157398401) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (1699867/4194304:ℚ) (2389496752308,2389496752334) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (4067301/4194304:ℚ) (9524343692511,9524343692517) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw102,pw0,![pw268,pw269,pw270,pw269]⟩

private def pw271 := cornerPower qLo qHi (18049221/16777216:ℚ) (11228052586757,11228052586769) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (5466309/16777216:ℚ) (1690762083859,1690762083882) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (15505211/16777216:ℚ) (8825257233470,8825257233480) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw271,pw272,pw273,pw272]⟩

private def gap37Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw27.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap38Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw45.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1011011 : Fin 3 → ℚ := ![(2123037/8388608:ℚ), (389141/1048576:ℚ), (-1230757/2097152:ℚ)]

private def mixed_1011011 : ℚ := (-52279/524288:ℚ)

private def form_1011011 : CornerBilinear := cornerBilinearOf 0 shift_1011011 mixed_1011011

private theorem check_1011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1011011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1011011) (cross:=mixed_1011011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1011011) (ps:=profiles) box_1011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt58 pt54 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw133,pw81,pw197] (by decide +kernel) (gx:=gap37Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private theorem check_101101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101101 :=
  adaptiveCornerCheck_split box_101101 false check_1011010 check_1011011

private theorem check_10110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10110 :=
  adaptiveCornerCheck_split box_10110 true check_101100 check_101101

private def box_10111 : RayRectangle := box_1011.half false true

private def pw274 := cornerPower qLo qHi (39456873/33554432:ℚ) (12928204263909,12928204263934) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (5902441/33554432:ℚ) (636502180505,636502180519) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (27651991/33554432:ℚ) (7359120725031,7359120725049) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw274,pw275,pw276,pw275]⟩

private def gap39Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw277 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.1)

private def shift_10111 : Fin 3 → ℚ := ![(3264857/16777216:ℚ), (1661827/4194304:ℚ), (-4583649/8388608:ℚ)]

private def mixed_10111 : ℚ := (-412977/2097152:ℚ)

private def form_10111 : CornerBilinear := cornerBilinearOf 0 shift_10111 mixed_10111

private theorem check_10111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10111) (cross:=mixed_10111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10111) (ps:=profiles) box_10111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt59 pt53 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw277,pw133,pw29,pw97] (by decide +kernel) (gx:=gap33Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private theorem check_1011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1011 :=
  adaptiveCornerCheck_split box_1011 false check_10110 check_10111

private theorem check_101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_split box_101 true check_1010 check_1011

private theorem check_10 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 false check_100 check_101

private def box_11 : RayRectangle := box_1.half false true

private def box_110 : RayRectangle := box_11.half true false

private def pw278 := cornerPower qLo qHi (21289399/16777216:ℚ) (14586600117883,14586600117923) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (3876425/16777216:ℚ) (980633153182,980633153201) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (12265033/16777216:ℚ) (6086449032565,6086449032588) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw278,pw279,pw279,pw280]⟩

private def gap40Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap40 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw281 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_110 : Fin 3 → ℚ := ![(158731/1048576:ℚ), (2496727/16777216:ℚ), (-482311/1048576:ℚ)]

private def mixed_110 : ℚ := (-1813693/8388608:ℚ)

private def form_110 : CornerBilinear := cornerBilinearOf 0 shift_110 mixed_110

private theorem check_110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110) (cross:=mixed_110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110) (ps:=profiles) box_110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt53 pt9 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw38,pw35,pw212,pw281] (by decide +kernel) (gx:=gap3Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private def box_111 : RayRectangle := box_11.half true true

private def pw282 := cornerPower qLo qHi (56362181/33554432:ℚ) (22750640252980,22750640253108) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (10746683/33554432:ℚ) (1645413094848,1645413094871) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw282,pw283,pw283,pw283]⟩

private def pw284 := cornerPower (2-qHi) (2-qLo) (16/27:ℚ) (8047950734647,8047950734695) (by decide +kernel)

private def shift_111 : Fin 3 → ℚ := ![(3264857/16777216:ℚ), (93385/1048576:ℚ), (-4583649/8388608:ℚ)]

private def mixed_111 : ℚ := (-405563/4194304:ℚ)

private def form_111 : CornerBilinear := cornerBilinearOf 0 shift_111 mixed_111

private theorem check_111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111) (cross:=mixed_111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111) (ps:=profiles) box_111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt60 pt61 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw284,pw97,pw143,pw45] (by decide +kernel) (gx:=gap3Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private theorem check_11 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 true check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 false check_10 check_11

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root true check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(11/40:ℚ), (11/40:ℚ), (9/20:ℚ), (0:ℚ)], ![(1089/4000:ℚ), (1089/4000:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(17/90:ℚ), (13/36:ℚ), (9/20:ℚ), (0:ℚ)], ![(187/1000:ℚ), (143/400:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(25/99:ℚ), (25/99:ℚ), (49/99:ℚ), (0:ℚ)], ![(1/4:ℚ), (1/4:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(19/132:ℚ), (13/36:ℚ), (49/99:ℚ), (0:ℚ)], ![(57/400:ℚ), (143/400:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(9/20:ℚ), (11/40:ℚ), (11/40:ℚ)], ![(459557793/1048576000:ℚ), (2354357963/8388608000:ℚ), (2357787693/8388608000:ℚ)], ![(9/20:ℚ), (13/36:ℚ), (17/90:ℚ)], ![(919343181/2097152000:ℚ), (306886899/838860800:ℚ), (821183143/4194304000:ℚ)], ![(49/99:ℚ), (25/99:ℚ), (25/99:ℚ)], ![(25310971/52428800:ℚ), (108385573/419430400:ℚ), (108557059/419430400:ℚ)], ![(49/99:ℚ), (13/36:ℚ), (19/132:ℚ)], ![(809971751/1677721600:ℚ), (122776771/335544320:ℚ), (126932997/838860800:ℚ)]]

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


end HlawkaExplicitHighZeroBox0Ray0
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(69/440:ℚ), (173/440:ℚ), (9/20:ℚ), (0:ℚ)], ![(621/4000:ℚ), (1557/4000:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(69/440:ℚ), (367/990:ℚ), (1871/3960:ℚ), (0:ℚ)], ![(621/4000:ℚ), (367/1000:ℚ), (1871/4000:ℚ), (1/100:ℚ)], ![(133/990:ℚ), (173/440:ℚ), (1871/3960:ℚ), (0:ℚ)], ![(133/1000:ℚ), (1557/4000:ℚ), (1871/4000:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(9/20:ℚ), (173/440:ℚ), (69/440:ℚ)], ![(2570128394551/5808000000000:ℚ), (50211045713647/127776000000000:ℚ), (21022129606231/127776000000000:ℚ)], ![(1871/3960:ℚ), (367/990:ℚ), (69/440:ℚ)], ![(531152530375451/1149984000000000:ℚ), (35760327525029/95832000000000:ℚ), (189707539324201/1149984000000000:ℚ)], ![(1871/3960:ℚ), (173/440:ℚ), (133/990:ℚ)], ![(532301084858579/1149984000000000:ℚ), (453556338774073/1149984000000000:ℚ), (13677214697279/95832000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(11/40:ℚ), (11/40:ℚ), (9/20:ℚ), (0:ℚ)], ![(1089/4000:ℚ), (1089/4000:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(17/90:ℚ), (13/36:ℚ), (9/20:ℚ), (0:ℚ)], ![(187/1000:ℚ), (143/400:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(25/99:ℚ), (25/99:ℚ), (49/99:ℚ), (0:ℚ)], ![(1/4:ℚ), (1/4:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(19/132:ℚ), (13/36:ℚ), (49/99:ℚ), (0:ℚ)], ![(57/400:ℚ), (143/400:ℚ), (49/100:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(9/20:ℚ), (11/40:ℚ), (11/40:ℚ)], ![(459557793/1048576000:ℚ), (2354357963/8388608000:ℚ), (2357787693/8388608000:ℚ)], ![(9/20:ℚ), (13/36:ℚ), (17/90:ℚ)], ![(919343181/2097152000:ℚ), (306886899/838860800:ℚ), (821183143/4194304000:ℚ)], ![(49/99:ℚ), (25/99:ℚ), (25/99:ℚ)], ![(25310971/52428800:ℚ), (108385573/419430400:ℚ), (108557059/419430400:ℚ)], ![(49/99:ℚ), (13/36:ℚ), (19/132:ℚ)], ![(809971751/1677721600:ℚ), (122776771/335544320:ℚ), (126932997/838860800:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  refine ⟨?_,?_⟩
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox11000Ray2.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox0Ray0.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj

#print axioms solution

