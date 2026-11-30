-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p00
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:56:00.712396+00:00
-- url     : https://prove2.me/submissions/58c1e4ab-cd29-460b-bdd0-8dff2e66641a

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

namespace HlawkaExplicitHighZeroBox11000Ray1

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

private def box_000000 : RayRectangle := box_00000.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.1)

private def pw1 := cornerPower qLo qHi (7600691/8388608:ℚ) (8552739441007,8552739441019) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (9176525/8388608:ℚ) (11529091226033,11529091226047) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw4 := cornerPower qLo qHi (5859657/8388608:ℚ) (5662846376947,5662846376971) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (7956809/8388608:ℚ) (9196521229310,9196521229318) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (8820407/8388608:ℚ) (10828047734257,10828047734266) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (26602419/33554432:ℚ) (6921340148092,6921340148113) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (32117837/33554432:ℚ) (9329964764879,9329964764887) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (34991027/33554432:ℚ) (10687031555708,10687031555716) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw7,pw8,pw9]⟩

private def pw10 := cornerPower qLo qHi (19648001/33554432:ℚ) (4281586838664,4281586838692) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (28036609/33554432:ℚ) (7522015800891,7522015800908) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (30683647/33554432:ℚ) (8678315565957,8678315565968) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw11]⟩

private def pw13 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.1)

private def pw14 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw16 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def pw17 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.1)

private def pw18 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def shift_000000 : Fin 3 → ℚ := ![(432831/4194304:ℚ), (534693/2097152:ℚ), (-170685/262144:ℚ)]

private def mixed_000000 : ℚ := (4859/524288:ℚ)

private def form_000000 : CornerBilinear := cornerBilinearOf 1 shift_000000 mixed_000000

private theorem check_000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000) (cross:=mixed_000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000) (ps:=profiles) box_000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_000001 : RayRectangle := box_00000.half true true

private def box_0000010 : RayRectangle := box_000001.half false false

private def box_00000100 : RayRectangle := box_0000010.half false false

private def box_000001000 : RayRectangle := box_00000100.half true false

private def pw19 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw20 := cornerPower qLo qHi (20009769/33554432:ℚ) (4407207816221,4407207816249) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (32592681/33554432:ℚ) (9549535153071,9549535153077) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (34516183/33554432:ℚ) (10458081952812,10458081952818) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw19,![pw20,pw21,pw22,pw20]⟩

private def pw23 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw24 := cornerPower qLo qHi (22490709/33554432:ℚ) (5304175976923,5304175976949) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (30879317/33554432:ℚ) (8766193584902,8766193584913) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (34132395/33554432:ℚ) (10274376184697,10274376184702) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (24587861/33554432:ℚ) (6109193386731,6109193386755) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw23,pw3,![pw24,pw25,pw26,pw27]⟩

private def pw28 := cornerPower qLo qHi (19065179/33554432:ℚ) (4082041675878,4082041675905) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (31648091/33554432:ℚ) (9114612117296,9114612117305) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (33363621/33554432:ℚ) (9910019374995,9910019374999) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (21162331/33554432:ℚ) (4816283921026,4816283921053) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw23,pw19,![pw28,pw29,pw30,pw31]⟩

private def pw32 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def pw33 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw33.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw34 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw35 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw35.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw35 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw36 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def pw37 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def shift_000001000 : Fin 3 → ℚ := ![(120631/1048576:ℚ), (2397785/8388608:ℚ), (-1278443/2097152:ℚ)]

private def mixed_000001000 : ℚ := (3329/131072:ℚ)

private def form_000001000 : CornerBilinear := cornerBilinearOf 1 shift_000001000 mixed_000001000

private theorem check_000001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000001000) (cross:=mixed_000001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000001000) (ps:=profiles) box_000001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw36,pw37,pw18,pw14] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_000001001 : RayRectangle := box_00000100.half true true

private def pw38 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw39 := cornerPower qLo qHi (4156459/8388608:ℚ) (3285789163844,3285789163872) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (8350763/8388608:ℚ) (9928589215759,9928589215762) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (8426453/8388608:ℚ) (10071599489786,10071599489789) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw38,![pw39,pw40,pw41,pw39]⟩

private def pw42 := cornerPower qLo qHi (15686953/33554432:ℚ) (2996591050474,2996591050502) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (32464169/33554432:ℚ) (9489924564651,9489924564657) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (32547543/33554432:ℚ) (9528582092695,9528582092701) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (17784105/33554432:ℚ) (3655926895855,3655926895883) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw23,pw38,![pw42,pw43,pw44,pw45]⟩

private def pw46 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw46.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw47 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.1)

private def pw48 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def shift_000001001 : Fin 3 → ℚ := ![(132521/1048576:ℚ), (651305/2097152:ℚ), (-1195469/2097152:ℚ)]

private def mixed_000001001 : ℚ := (5707/131072:ℚ)

private def form_000001001 : CornerBilinear := cornerBilinearOf 1 shift_000001001 mixed_000001001

private theorem check_000001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000001001) (cross:=mixed_000001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000001001) (ps:=profiles) box_000001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt7 pt6 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw35,pw37,pw47,pw48] (by decide +kernel) (gx:=gap1Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_00000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000100 :=
  adaptiveCornerCheck_split box_00000100 true check_000001000 check_000001001

private def box_00000101 : RayRectangle := box_0000010.half false true

private def pw49 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw50 := cornerPower qLo qHi (21542951/33554432:ℚ) (4954300789215,4954300789241) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (29931559/33554432:ℚ) (8343596304459,8343596304472) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (32983001/33554432:ℚ) (9731428984949,9731428984954) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (25737255/33554432:ℚ) (6567980710750,6567980710772) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw49,pw3,![pw50,pw51,pw52,pw53]⟩

private def pw54 := cornerPower qLo qHi (14749051/33554432:ℚ) (2717633398154,2717633398181) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (31526267/33554432:ℚ) (9059066086661,9059066086670) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (31388293/33554432:ℚ) (8996307880970,8996307880980) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (18943355/33554432:ℚ) (4040777302580,4040777302607) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw49,pw38,![pw54,pw55,pw56,pw57]⟩

private def pw58 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw58.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw58 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap5Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw46.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw59 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def pw60 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def shift_00000101 : Fin 3 → ℚ := ![(65193/524288:ℚ), (5083807/16777216:ℚ), (-615403/1048576:ℚ)]

private def mixed_00000101 : ℚ := (77/2048:ℚ)

private def form_00000101 : CornerBilinear := cornerBilinearOf 1 shift_00000101 mixed_00000101

private theorem check_00000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000101) (cross:=mixed_00000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000101) (ps:=profiles) box_00000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt8 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw59,pw16,pw47,pw60] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_0000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000010 :=
  adaptiveCornerCheck_split box_0000010 false check_00000100 check_00000101

private def box_0000011 : RayRectangle := box_000001.half false true

private def pw61 := cornerPower qLo qHi (12876775/33554432:ℚ) (2191524268326,2191524268352) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (29653991/33554432:ℚ) (8221294947891,8221294947905) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (29066265/33554432:ℚ) (7964539818426,7964539818441) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (21265383/33554432:ℚ) (4853509519568,4853509519594) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw3,pw38,![pw61,pw62,pw63,pw64]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw14.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw65 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0000011 : Fin 3 → ℚ := ![(16889/131072:ℚ), (5149971/16777216:ℚ), (-1220439/2097152:ℚ)]

private def mixed_0000011 : ℚ := (11337/262144:ℚ)

private def form_0000011 : CornerBilinear := cornerBilinearOf 1 shift_0000011 mixed_0000011

private theorem check_0000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000011) (cross:=mixed_0000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000011) (ps:=profiles) box_0000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt10 pt3 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw48,pw16,pw37,pw65] (by decide +kernel) (gx:=gap6Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000001 :=
  adaptiveCornerCheck_split box_000001 false check_0000010 check_0000011

private theorem check_00000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000 :=
  adaptiveCornerCheck_split box_00000 true check_000000 check_000001

private def box_00001 : RayRectangle := box_0000.half false true

private def pw66 := cornerPower qLo qHi (22262535/33554432:ℚ) (5219139059626,5219139059652) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (28069113/33554432:ℚ) (7535842285408,7535842285426) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (39039751/33554432:ℚ) (12712255493348,12712255493371) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw38,pw0,![pw66,pw66,pw67,pw68]⟩

private def pw69 := cornerPower qLo qHi (2288119/8388608:ℚ) (1275693252178,1275693252198) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (6482423/8388608:ℚ) (6645986160743,6645986160765) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (6100489/8388608:ℚ) (6036144986123,6036144986146) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw38,pw38,![pw69,pw70,pw71,pw70]⟩

private def pw72 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw46.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw73 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw74 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.1)

private def shift_00001 : Fin 3 → ℚ := ![(542795/2097152:ℚ), (6602205/16777216:ℚ), (-3490281/8388608:ℚ)]

private def mixed_00001 : ℚ := (615585/2097152:ℚ)

private def form_00001 : CornerBilinear := cornerBilinearOf 1 shift_00001 mixed_00001

private theorem check_00001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00001) (cross:=mixed_00001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00001) (ps:=profiles) box_00001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt11 pt12 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw73,pw15,pw16,pw74] (by decide +kernel) (gx:=gap5Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_0000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_split box_0000 false check_00000 check_00001

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half true false

private def box_000100 : RayRectangle := box_00010.half false false

private def box_0001000 : RayRectangle := box_000100.half false false

private def box_00010000 : RayRectangle := box_0001000.half true false

private def box_000100000 : RayRectangle := box_00010000.half false false

private def box_0001000000 : RayRectangle := box_000100000.half true false

private def box_00010000000 : RayRectangle := box_0001000000.half false false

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

private def box_00010000001 : RayRectangle := box_0001000000.half false true

private def pw75 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (2019535/4194304:ℚ) (3139925889889,3139925889917) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (4116687/4194304:ℚ) (9708288962671,9708288962676) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (4140849/4194304:ℚ) (9798756133645,9798756133649) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (2150607/4194304:ℚ) (3468999218093,3468999218120) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw75,pw38,![pw76,pw77,pw78,pw79]⟩

private def pw80 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw81 := cornerPower qLo qHi (3621593/8388608:ℚ) (2641320609805,2641320609831) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (8340185/8388608:ℚ) (9908663084853,9908663084856) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (8174887/8388608:ℚ) (9599210494218,9599210494224) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (3883737/8388608:ℚ) (2950699630053,2950699630080) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw75,pw80,![pw81,pw82,pw83,pw84]⟩

private def pw85 := cornerPower qLo qHi (7009573/16777216:ℚ) (2507577160629,2507577160655) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (16446757/16777216:ℚ) (9689615102447,9689615102452) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (16059099/16777216:ℚ) (9330130976481,9330130976489) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (8058149/16777216:ℚ) (3127619038195,3127619038223) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw23,pw80,![pw85,pw86,pw87,pw88]⟩

private def pw89 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.1)

private def gap8Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw33.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw90 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def gap9Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-7/16:ℚ) pw90.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-7/16:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw90 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw91 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_00010000001 : Fin 3 → ℚ := ![(71769/524288:ℚ), (5546143/16777216:ℚ), (-556201/1048576:ℚ)]

private def mixed_00010000001 : ℚ := (2101/32768:ℚ)

private def form_00010000001 : CornerBilinear := cornerBilinearOf 1 shift_00010000001 mixed_00010000001

private theorem check_00010000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010000001) (cross:=mixed_00010000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010000001) (ps:=profiles) box_00010000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt15 pt8 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw37,pw37,pw91] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_0001000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000000 :=
  adaptiveCornerCheck_split box_0001000000 false check_00010000000 check_00010000001

private def box_0001000001 : RayRectangle := box_000100000.half true true

private def box_00010000010 : RayRectangle := box_0001000001.half false false

private theorem check_00010000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000010 :=
  adaptiveCornerCheck_omitted (r:=box_00010000010) (main:=1) ![⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2398568731244,2398568731270),
    (6165745954114,6165745954171),
    (5634096291049,5634096291111)⟩,⟨(2546421912146,2546421912172),
    (6419674209098,6419674209153),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010000011 : RayRectangle := box_0001000001.half false true

private theorem check_00010000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000011 :=
  adaptiveCornerCheck_omitted (r:=box_00010000011) (main:=1) ![⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2398568731244,2398568731270),
    (6165745954114,6165745954171),
    (5634096291049,5634096291111)⟩,⟨(2851796025968,2851796025995),
    (6666666666663,6666666666715),
    (5904169184603,5904169184663)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000001 :=
  adaptiveCornerCheck_split box_0001000001 false check_00010000010 check_00010000011

private theorem check_000100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000 :=
  adaptiveCornerCheck_split box_000100000 true check_0001000000 check_0001000001

private def box_000100001 : RayRectangle := box_00010000.half false true

private def pw92 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw93 := cornerPower qLo qHi (48313/131072:ℚ) (2055911756743,2055911756768) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (130233/131072:ℚ) (9898735678089,9898735678093) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (123719/131072:ℚ) (9125557431851,9125557431860) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (56505/131072:ℚ) (2635227861744,2635227861771) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw23,pw92,![pw93,pw94,pw95,pw96]⟩

private def pw97 := cornerPower qLo qHi (11440595/33554432:ℚ) (1816958445212,1816958445236) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (32412115/33554432:ℚ) (9465818417483,9465818417490) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (30502445/33554432:ℚ) (8597227107956,8597227107968) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (15634899/33554432:ℚ) (2980846144074,2980846144102) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw49,pw92,![pw97,pw98,pw99,pw100]⟩

private def pw101 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap10Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw101.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw101 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw102 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def pw103 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_000100001 : Fin 3 → ℚ := ![(76075/524288:ℚ), (5742479/16777216:ℚ), (-533069/1048576:ℚ)]

private def mixed_000100001 : ℚ := (10369/131072:ℚ)

private def form_000100001 : CornerBilinear := cornerBilinearOf 1 shift_000100001 mixed_000100001

private theorem check_000100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100001) (cross:=mixed_000100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100001) (ps:=profiles) box_000100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt17 pt10 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw37,pw37,pw103] (by decide +kernel) (gx:=gap4Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_00010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000 :=
  adaptiveCornerCheck_split box_00010000 false check_000100000 check_000100001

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

private def box_0001000110 : RayRectangle := box_000100011.half true false

private def box_00010001100 : RayRectangle := box_0001000110.half false false

private def box_000100011000 : RayRectangle := box_00010001100.half true false

private theorem check_000100011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100011000 :=
  adaptiveCornerCheck_omitted (r:=box_000100011000) (main:=1) ![⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1974967839573,1974967839597),
    (5634096291049,5634096291111),
    (5354505562457,5354505562521)⟩,⟨(2697513854924,2697513854951),
    (6419674209098,6419674209153),
    (5904169184603,5904169184663)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000100011001 : RayRectangle := box_00010001100.half true true

private theorem check_000100011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100011001 :=
  adaptiveCornerCheck_omitted (r:=box_000100011001) (main:=1) ![⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1709780940572,1709780940595),
    (5354505562457,5354505562521),
    (5064145854069,5064145854135)⟩,⟨(2398568731244,2398568731270),
    (6165745954114,6165745954171),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00010001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001100 :=
  adaptiveCornerCheck_split box_00010001100 true check_000100011000 check_000100011001

private def box_00010001101 : RayRectangle := box_0001000110.half false true

private def pw104 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (11904091/33554432:ℚ) (1935003861197,1935003861221) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (32875611/33554432:ℚ) (9681257688527,9681257688532) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (31087525/33554432:ℚ) (8860060945430,8860060945440) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (15049819/33554432:ℚ) (2805992807769,2805992807796) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw104,pw92,![pw105,pw106,pw107,pw108]⟩

private def pw109 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw110 := cornerPower qLo qHi (10276107/33554432:ℚ) (1532689042527,1532689042549) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (33344779/33554432:ℚ) (9901150356347,9901150356350) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (30618357/33554432:ℚ) (8649065714045,8649065714057) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (13421835/33554432:ℚ) (2340362866093,2340362866119) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw104,pw109,![pw110,pw111,pw112,pw113]⟩

private def pw114 := cornerPower qLo qHi (4908249/16777216:ℚ) (1425468490576,1425468490598) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (16442585/16777216:ℚ) (9685719655287,9685719655292) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (15014695/16777216:ℚ) (8386861056320,8386861056333) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (7005401/16777216:ℚ) (2505212055670,2505212055696) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw49,pw109,![pw114,pw115,pw116,pw117]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw58.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw58 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw118 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def gap12Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-5/16:ℚ) pw118.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw118 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010001101 : Fin 3 → ℚ := ![(42057/262144:ℚ), (6148357/16777216:ℚ), (-466685/1048576:ℚ)]

private def mixed_00010001101 : ℚ := (3887/32768:ℚ)

private def form_00010001101 : CornerBilinear := cornerBilinearOf 1 shift_00010001101 mixed_00010001101

private theorem check_00010001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010001101) (cross:=mixed_00010001101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010001101) (ps:=profiles) box_00010001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt20 pt18 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw37,pw33,pw102] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_0001000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000110 :=
  adaptiveCornerCheck_split box_0001000110 false check_00010001100 check_00010001101

private def box_0001000111 : RayRectangle := box_000100011.half true true

private def box_00010001110 : RayRectangle := box_0001000111.half false false

private theorem check_00010001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001110 :=
  adaptiveCornerCheck_omitted (r:=box_00010001110) (main:=1) ![⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1339159542896,1339159542917),
    (5064145854069,5064145854135),
    (4444444444440,4444444444509)⟩,⟨(1974967839573,1974967839597),
    (5904169184603,5904169184663),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010001111 : RayRectangle := box_0001000111.half false true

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
  adaptiveCornerCheck_split box_0001000111 false check_00010001110 check_00010001111

private theorem check_000100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100011 :=
  adaptiveCornerCheck_split box_000100011 true check_0001000110 check_0001000111

private theorem check_00010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001 :=
  adaptiveCornerCheck_split box_00010001 false check_000100010 check_000100011

private theorem check_0001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000 :=
  adaptiveCornerCheck_split box_0001000 true check_00010000 check_00010001

private def box_0001001 : RayRectangle := box_000100.half false true

private def box_00010010 : RayRectangle := box_0001001.half true false

private def pw119 := cornerPower qLo qHi (9592953/33554432:ℚ) (1374362306988,1374362307009) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (30564473/33554432:ℚ) (8624953200829,8624953200841) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (28155783/33554432:ℚ) (7572755576639,7572755576656) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (17981561/33554432:ℚ) (3720471614120,3720471614147) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw3,pw92,![pw119,pw120,pw121,pw122]⟩

private def shift_00010010 : Fin 3 → ℚ := ![(80853/524288:ℚ), (5876263/16777216:ℚ), (-519433/1048576:ℚ)]

private def mixed_00010010 : ℚ := (12317/131072:ℚ)

private def form_00010010 : CornerBilinear := cornerBilinearOf 1 shift_00010010 mixed_00010010

private theorem check_00010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010010) (cross:=mixed_00010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010010) (ps:=profiles) box_00010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt18 pt11 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw16,pw33,pw48] (by decide +kernel) (gx:=gap6Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_00010011 : RayRectangle := box_0001001.half true true

private def pw123 := cornerPower qLo qHi (8217495/33554432:ℚ) (1075403288404,1075403288423) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (33383319/33554432:ℚ) (9919294450022,9919294450026) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (29531241/33554432:ℚ) (8167421949254,8167421949269) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (12411799/33554432:ℚ) (2067429322129,2067429322154) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw49,pw72,![pw123,pw124,pw125,pw126]⟩

private def pw127 := cornerPower qLo qHi (6412977/33554432:ℚ) (725943746871,725943746886) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (31578801/33554432:ℚ) (9083003758288,9083003758297) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (27141455/33554432:ℚ) (7144936612621,7144936612640) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (14801585/33554432:ℚ) (2732991524454,2732991524481) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw3,pw72,![pw127,pw128,pw129,pw130]⟩

private def pw131 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap13Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw131.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw131 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw132 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw133 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def shift_00010011 : Fin 3 → ℚ := ![(189441/1048576:ℚ), (6520621/16777216:ℚ), (-51505/131072:ℚ)]

private def mixed_00010011 : ℚ := (10781/65536:ℚ)

private def form_00010011 : CornerBilinear := cornerBilinearOf 1 shift_00010011 mixed_00010011

private theorem check_00010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010011) (cross:=mixed_00010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010011) (ps:=profiles) box_00010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt23 pt22 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw37,pw33,pw133] (by decide +kernel) (gx:=gap6Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_0001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001 :=
  adaptiveCornerCheck_split box_0001001 true check_00010010 check_00010011

private theorem check_000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100 :=
  adaptiveCornerCheck_split box_000100 false check_0001000 check_0001001

private def box_000101 : RayRectangle := box_00010.half false true

private def pw134 := cornerPower qLo qHi (2913417/33554432:ℚ) (207876033718,207876033726) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (28079241/33554432:ℚ) (7540152427862,7540152427879) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (22252407/33554432:ℚ) (5215376276891,5215376276917) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (19690633/33554432:ℚ) (4296320698257,4296320698284) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw38,pw72,![pw134,pw135,pw136,pw137]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw131.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw131 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw138 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_000101 : Fin 3 → ℚ := ![(919483/4194304:ℚ), (1725483/4194304:ℚ), (-1595277/4194304:ℚ)]

private def mixed_000101 : ℚ := (224739/1048576:ℚ)

private def form_000101 : CornerBilinear := cornerBilinearOf 1 shift_000101 mixed_000101

private theorem check_000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101) (cross:=mixed_000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101) (ps:=profiles) box_000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt24 pt13 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw138,pw16,pw58,pw60] (by decide +kernel) (gx:=gap5Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_00010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_split box_00010 false check_000100 check_000101

private def box_00011 : RayRectangle := box_0001.half true true

private def box_000110 : RayRectangle := box_00011.half false false

private def box_0001100 : RayRectangle := box_000110.half true false

private def box_00011000 : RayRectangle := box_0001100.half false false

private def box_000110000 : RayRectangle := box_00011000.half true false

private theorem check_000110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110000 :=
  adaptiveCornerCheck_omitted (r:=box_000110000) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(899171284973,899171284991),
    (4444444444440,4444444444509),
    (3756064194031,3756064194101)⟩,⟨(1339159542896,1339159542917),
    (5634096291049,5634096291111),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000110001 : RayRectangle := box_00011000.half true true

private theorem check_000110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110001 :=
  adaptiveCornerCheck_omitted (r:=box_000110001) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩,⟨(899171284973,899171284991),
    (5064145854069,5064145854135),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011000 :=
  adaptiveCornerCheck_split box_00011000 true check_000110000 check_000110001

private def box_00011001 : RayRectangle := box_0001100.half false true

private def box_000110010 : RayRectangle := box_00011001.half false false

private def box_0001100100 : RayRectangle := box_000110010.half true false

private def box_00011001000 : RayRectangle := box_0001100100.half false false

private theorem check_00011001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011001000 :=
  adaptiveCornerCheck_omitted (r:=box_00011001000) (main:=1) ![⟨(7864698390614,7864698390629),
    (9248618931175,9248618931191),
    (9053944576526,9053944576545)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(899171284973,899171284991),
    (4444444444440,4444444444509),
    (3756064194031,3756064194101)⟩,⟨(1974967839573,1974967839597),
    (5904169184603,5904169184663),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00011001001 : RayRectangle := box_0001100100.half false true

private def pw139 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (3882105/16777216:ℚ) (982911545766,982911545785) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (16465017/16777216:ℚ) (9706671487729,9706671487734) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (14467975/16777216:ℚ) (7908018193450,7908018193466) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (6503545/16777216:ℚ) (2226780377546,2226780377571) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw139,pw72,![pw140,pw141,pw142,pw143]⟩

private def pw144 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw145 := cornerPower qLo qHi (6203297/33554432:ℚ) (688685111956,688685111972) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (33466273/33554432:ℚ) (9958389611328,9958389611332) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (28399711/33554432:ℚ) (7677002858120,7677002858136) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (11446177/33554432:ℚ) (1818363739155,1818363739179) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw139,pw144,![pw145,pw146,pw147,pw148]⟩

private def pw149 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw150 := cornerPower qLo qHi (3656133/16777216:ℚ) (893786160280,893786160297) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (16239045/16777216:ℚ) (9496375197992,9496375197998) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (14169659/16777216:ℚ) (7651143776662,7651143776679) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (6801861/16777216:ℚ) (2390829776098,2390829776124) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw149,pw72,![pw150,pw151,pw152,pw153]⟩

private def pw154 := cornerPower qLo qHi (2879731/16777216:ℚ) (612238253382,612238253397) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (16511219/16777216:ℚ) (9749877488261,9749877488265) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (13897485/16777216:ℚ) (7419522068093,7419522068111) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (6025459/16777216:ℚ) (1972967843779,1972967843803) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw149,pw144,![pw154,pw155,pw156,pw157]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (-27/32:ℚ) (-13/16:ℚ) pw73.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-27/32:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw73 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw158 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def gap16Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-3/16:ℚ) pw158.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw158 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00011001001 : Fin 3 → ℚ := ![(26195/131072:ℚ), (3485529/8388608:ℚ), (-146697/524288:ℚ)]

private def mixed_00011001001 : ℚ := (8109/32768:ℚ)

private def form_00011001001 : CornerBilinear := cornerBilinearOf 1 shift_00011001001 mixed_00011001001

private theorem check_00011001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011001001) (cross:=mixed_00011001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011001001) (ps:=profiles) box_00011001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt27 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw131,pw37,pw58,pw138] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_0001100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001100100 :=
  adaptiveCornerCheck_split box_0001100100 false check_00011001000 check_00011001001

private def box_0001100101 : RayRectangle := box_000110010.half true true

private theorem check_0001100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001100101 :=
  adaptiveCornerCheck_omitted (r:=box_0001100101) (main:=1) ![⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩,⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000110010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110010 :=
  adaptiveCornerCheck_split box_000110010 true check_0001100100 check_0001100101

private def box_000110011 : RayRectangle := box_00011001.half false true

private def box_0001100110 : RayRectangle := box_000110011.half true false

private def pw159 := cornerPower qLo qHi (4878841/33554432:ℚ) (470651815935,470651815948) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (32141817/33554432:ℚ) (9341008009761,9341008009769) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (26578439/33554432:ℚ) (6911454100356,6911454100376) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (13267449/33554432:ℚ) (2297839042355,2297839042381) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw3,pw144,![pw159,pw160,pw161,pw162]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw14.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw163 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0001100110 : Fin 3 → ℚ := ![(223959/1048576:ℚ), (7158245/16777216:ℚ), (-32693/131072:ℚ)]

private def mixed_0001100110 : ℚ := (4667/16384:ℚ)

private def form_0001100110 : CornerBilinear := cornerBilinearOf 1 shift_0001100110 mixed_0001100110

private theorem check_0001100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001100110) (cross:=mixed_0001100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001100110) (ps:=profiles) box_0001100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt29 pt24 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw163,pw37,pw58,pw102] (by decide +kernel) (gx:=gap17Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_0001100111 : RayRectangle := box_000110011.half true true

private def box_00011001110 : RayRectangle := box_0001100111.half false false

private def box_000110011100 : RayRectangle := box_00011001110.half true false

private def pw164 := cornerPower qLo qHi (5/32:ℚ) (527515193131,527515193144) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.1)

private def pw165 := cornerPower qLo qHi (4999189/33554432:ℚ) (489185104490,489185104503) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (33310741/33554432:ℚ) (9885135939222,9885135939226) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (27506667/33554432:ℚ) (7297915670364,7297915670382) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (11290645/33554432:ℚ) (1779358195318,1779358195342) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw149,pw164,![pw165,pw166,pw167,pw168]⟩

private def pw169 := cornerPower qLo qHi (25/32:ℚ) (6762016379352,6762016379372) (HlawkaLower.criticalCornerPowers.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw170 := cornerPower qLo qHi (5317881/33554432:ℚ) (539525686531,539525686544) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (32580857/33554432:ℚ) (9544044810135,9544044810141) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (27187975/33554432:ℚ) (7164356269910,7164356269929) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (12657913/33554432:ℚ) (2132780872291,2132780872317) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw169,pw144,![pw170,pw171,pw172,pw173]⟩

private def pw174 := cornerPower qLo qHi (2281717/16777216:ℚ) (423346891116,423346891128) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (16437493/16777216:ℚ) (9680965976362,9680965976367) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (13446923/16777216:ℚ) (7041900649915,7041900649935) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (5951733/16777216:ℚ) (1934842841895,1934842841920) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw169,pw164,![pw174,pw175,pw176,pw177]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-25/32:ℚ) pw60.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-25/32:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw60 (B:=(25/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw178 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def gap19Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-5/32:ℚ) pw178.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-5/32:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw178 (B:=(5/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000110011100 : Fin 3 → ℚ := ![(117663/524288:ℚ), (3701395/8388608:ℚ), (-84509/524288:ℚ)]

private def mixed_000110011100 : ℚ := (2913/8192:ℚ)

private def form_000110011100 : CornerBilinear := cornerBilinearOf 1 shift_000110011100 mixed_000110011100

private theorem check_000110011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000110011100) (cross:=mixed_000110011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000110011100) (ps:=profiles) box_000110011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt31 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw158,pw37,pw65,pw138] (by decide +kernel) (gx:=gap18Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_000110011101 : RayRectangle := box_00011001110.half true true

private theorem check_000110011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110011101 :=
  adaptiveCornerCheck_omitted (r:=box_000110011101) (main:=1) ![⟨(6977617654195,6977617654214),
    (8856253776909,8856253776931),
    (8655380965571,8655380965596)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(446386514298,446386514310),
    (3376097236044,3376097236114),
    (2962962962958,2962962963027)⟩,⟨(1840611287094,1840611287117),
    (5634096291049,5634096291111),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00011001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011001110 :=
  adaptiveCornerCheck_split box_00011001110 true check_000110011100 check_000110011101

private def box_00011001111 : RayRectangle := box_0001100111.half false true

private def pw179 := cornerPower qLo qHi (955851/8388608:ℚ) (319819799219,319819799229) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (8295883/8388608:ℚ) (9825370574846,9825370574850) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (6646325/8388608:ℚ) (6914282098734,6914282098754) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (2790859/8388608:ℚ) (1747688366750,1747688366774) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw169,pw13,![pw179,pw180,pw181,pw182]⟩

private def pw183 := cornerPower qLo qHi (3398987/33554432:ℚ) (265407184085,265407184095) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (32759115/33554432:ℚ) (9626940486982,9626940486987) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (25961141/33554432:ℚ) (6658766486217,6658766486238) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (11787595/33554432:ℚ) (1905076456769,1905076456793) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw183,pw184,pw185,pw186]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (-25/32:ℚ) (-3/4:ℚ) pw14.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-25/32:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw187 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap21Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-1/8:ℚ) pw187.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw187 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00011001111 : Fin 3 → ℚ := ![(129117/524288:ℚ), (7732391/16777216:ℚ), (-40163/524288:ℚ)]

private def mixed_00011001111 : ℚ := (14623/32768:ℚ)

private def form_00011001111 : CornerBilinear := cornerBilinearOf 1 shift_00011001111 mixed_00011001111

private theorem check_00011001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011001111) (cross:=mixed_00011001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011001111) (ps:=profiles) box_00011001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt34 pt30 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw158,pw37,pw73,pw138] (by decide +kernel) (gx:=gap20Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_0001100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001100111 :=
  adaptiveCornerCheck_split box_0001100111 false check_00011001110 check_00011001111

private theorem check_000110011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110011 :=
  adaptiveCornerCheck_split box_000110011 true check_0001100110 check_0001100111

private theorem check_00011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011001 :=
  adaptiveCornerCheck_split box_00011001 false check_000110010 check_000110011

private theorem check_0001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001100 :=
  adaptiveCornerCheck_split box_0001100 false check_00011000 check_00011001

private def box_0001101 : RayRectangle := box_000110.half true true

private def box_00011010 : RayRectangle := box_0001101.half true false

private def box_000110100 : RayRectangle := box_00011010.half false false

private theorem check_000110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110100 :=
  adaptiveCornerCheck_omitted (r:=box_000110100) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩,⟨(527515193131,527515193144),
    (4444444444440,4444444444509),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000110101 : RayRectangle := box_00011010.half false true

private def box_0001101010 : RayRectangle := box_000110101.half false false

private theorem check_0001101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001101010 :=
  adaptiveCornerCheck_omitted (r:=box_0001101010) (main:=1) ![⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩,⟨(1111111111109,1111111111128),
    (5064145854069,5064145854135),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001101011 : RayRectangle := box_000110101.half false true

private def box_00011010110 : RayRectangle := box_0001101011.half false false

private theorem check_00011010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011010110 :=
  adaptiveCornerCheck_omitted (r:=box_00011010110) (main:=1) ![⟨(6977617654195,6977617654214),
    (8856253776909,8856253776931),
    (8655380965571,8655380965596)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩,⟨(1458978784957,1458978784979),
    (5354505562457,5354505562521),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00011010111 : RayRectangle := box_0001101011.half false true

private def box_000110101110 : RayRectangle := box_00011010111.half true false

private theorem check_000110101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110101110 :=
  adaptiveCornerCheck_omitted (r:=box_000110101110) (main:=1) ![⟨(6548922897766,6548922897788),
    (8655380965571,8655380965596),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(299723761657,299723761667),
    (2962962962958,2962962963027),
    (2504042796019,2504042796085)⟩,⟨(1840611287094,1840611287117),
    (5634096291049,5634096291111),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000110101111 : RayRectangle := box_00011010111.half true true

private theorem check_000110101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110101111 :=
  adaptiveCornerCheck_omitted (r:=box_000110101111) (main:=1) ![⟨(6548922897766,6548922897788),
    (8655380965571,8655380965596),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(175838397709,175838397717),
    (2504042796019,2504042796085),
    (1975308641971,1975308642033)⟩,⟨(1582545579396,1582545579418),
    (5354505562457,5354505562521),
    (4761456152524,4761456152591)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00011010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011010111 :=
  adaptiveCornerCheck_split box_00011010111 true check_000110101110 check_000110101111

private theorem check_0001101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001101011 :=
  adaptiveCornerCheck_split box_0001101011 false check_00011010110 check_00011010111

private theorem check_000110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110101 :=
  adaptiveCornerCheck_split box_000110101 false check_0001101010 check_0001101011

private theorem check_00011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011010 :=
  adaptiveCornerCheck_split box_00011010 false check_000110100 check_000110101

private def box_00011011 : RayRectangle := box_0001101.half true true

private def box_000110110 : RayRectangle := box_00011011.half false false

private def box_0001101100 : RayRectangle := box_000110110.half true false

private theorem check_0001101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001101100 :=
  adaptiveCornerCheck_omitted (r:=box_0001101100) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1975308641971,1975308642033),
    (1316872427980,1316872428031)⟩,⟨(299723761657,299723761667),
    (3756064194031,3756064194101),
    (1316872427980,1316872428031)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001101101 : RayRectangle := box_000110110.half true true

private theorem check_0001101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001101101 :=
  adaptiveCornerCheck_omitted (r:=box_0001101101) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (0,0)⟩,⟨(175838397709,175838397717),
    (3376097236044,3376097236114),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110110 :=
  adaptiveCornerCheck_split box_000110110 true check_0001101100 check_0001101101

private def box_000110111 : RayRectangle := box_00011011.half false true

private theorem check_000110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110111 :=
  adaptiveCornerCheck_omitted (r:=box_000110111) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(899171284973,899171284991),
    (5064145854069,5064145854135),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011011 :=
  adaptiveCornerCheck_split box_00011011 false check_000110110 check_000110111

private theorem check_0001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001101 :=
  adaptiveCornerCheck_split box_0001101 true check_00011010 check_00011011

private theorem check_000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110 :=
  adaptiveCornerCheck_split box_000110 true check_0001100 check_0001101

private def box_000111 : RayRectangle := box_00011.half false true

private def box_0001110 : RayRectangle := box_000111.half true false

private def pw188 := cornerPower qLo qHi (10299/1048576:ℚ) (6572106549,6572106552) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (927803/1048576:ℚ) (8236989827797,8236989827811) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (645061/1048576:ℚ) (4629928612288,4629928612315) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (534587/1048576:ℚ) (3437710199370,3437710199398) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw38,pw13,![pw188,pw189,pw190,pw191]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw187.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw187 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001110 : Fin 3 → ℚ := ![(777513/2097152:ℚ), (9244379/16777216:ℚ), (373585/2097152:ℚ)]

private def mixed_0001110 : ℚ := (430141/524288:ℚ)

private def form_0001110 : CornerBilinear := cornerBilinearOf 1 shift_0001110 mixed_0001110

private theorem check_0001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001110) (cross:=mixed_0001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001110) (ps:=profiles) box_0001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt35 pt25 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw163,pw37,pw73,pw103] (by decide +kernel) (gx:=gap5Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_0001111 : RayRectangle := box_000111.half true true

private def box_00011110 : RayRectangle := box_0001111.half false false

private def box_000111100 : RayRectangle := box_00011110.half true false

private def box_0001111000 : RayRectangle := box_000111100.half false false

private def box_00011110000 : RayRectangle := box_0001111000.half false false

private def box_000111100000 : RayRectangle := box_00011110000.half true false

private def pw192 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (HlawkaLower.criticalCornerPowers.2.2.2.1.1)

private def pw193 := cornerPower qLo qHi (2686727/33554432:ℚ) (182829744039,182829744047) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (33095431/33554432:ℚ) (9784057391275,9784057391280) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (25624825/33554432:ℚ) (6522564042630,6522564042652) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (11075335/33554432:ℚ) (1725878087648,1725878087671) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw3,pw192,![pw193,pw194,pw195,pw196]⟩

private def pw197 := cornerPower qLo qHi (23/32:ℚ) (5924903518724,5924903518747) (HlawkaLower.criticalCornerPowers.2.2.2.2.2.2.1)

private def pw198 := cornerPower qLo qHi (2979467/33554432:ℚ) (215394944182,215394944190) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (32339595/33554432:ℚ) (9432272227814,9432272227821) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (25332085/33554432:ℚ) (6404856947217,6404856947239) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (12416651/33554432:ℚ) (2068710429032,2068710429057) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw197,pw13,![pw198,pw199,pw200,pw201]⟩

private def pw202 := cornerPower qLo qHi (142461/2097152:ℚ) (140886225104,140886225111) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (2043005/2097152:ℚ) (9593875230527,9593875230533) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (1561475/2097152:ℚ) (6265769708446,6265769708469) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (732285/2097152:ℚ) (1886912444274,1886912444298) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw197,pw192,![pw202,pw203,pw204,pw205]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-23/32:ℚ) pw36.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-23/32:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw36 (B:=(23/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw206 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (HlawkaLower.criticalCornerPowers.2.1.2.1)

private def gap24Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-3/32:ℚ) pw206.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-3/32:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw206 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000111100000 : Fin 3 → ℚ := ![(38361/131072:ℚ), (8426907/16777216:ℚ), (26021/131072:ℚ)]

private def mixed_000111100000 : ℚ := (12169/16384:ℚ)

private def form_000111100000 : CornerBilinear := cornerBilinearOf 1 shift_000111100000 mixed_000111100000

private theorem check_000111100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000111100000) (cross:=mixed_000111100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000111100000) (ps:=profiles) box_000111100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt37 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw187,pw37,pw60,pw101] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_000111100001 : RayRectangle := box_00011110000.half true true

private theorem check_000111100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111100001 :=
  adaptiveCornerCheck_omitted (r:=box_000111100001) (main:=1) ![⟨(6130344405266,6130344405289),
    (8451144436577,8451144436606),
    (8243344026051,8243344026083)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(175838397709,175838397717),
    (2504042796019,2504042796085),
    (1975308641971,1975308642033)⟩,⟨(1840611287094,1840611287117),
    (5634096291049,5634096291111),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00011110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011110000 :=
  adaptiveCornerCheck_split box_00011110000 true check_000111100000 check_000111100001

private def box_00011110001 : RayRectangle := box_0001111000.half false true

private def pw207 := cornerPower qLo qHi (1608919/33554432:ℚ) (81113392789,81113392794) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (33066199/33554432:ℚ) (9770363835068,9770363835073) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (24605481/33554432:ℚ) (6116133699253,6116133699276) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (11046103/33554432:ℚ) (1718663770155,1718663770179) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw197,pw34,![pw207,pw208,pw209,pw210]⟩

private def pw211 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw212 := cornerPower qLo qHi (20045/262144:ℚ) (169955686048,169955686056) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (249421/262144:ℚ) (9241742515853,9241742515861) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (192947/262144:ℚ) (6152314005443,6152314005466) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (101965/262144:ℚ) (2238848119438,2238848119464) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw211,pw13,![pw212,pw213,pw214,pw215]⟩

private def pw216 := cornerPower qLo qHi (1230617/33554432:ℚ) (53037747266,53037747270) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (32687897/33554432:ℚ) (9593790102215,9593790102220) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (23935207/33554432:ℚ) (5854177228191,5854177228215) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (11716377/33554432:ℚ) (1886865733214,1886865733238) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw211,pw34,![pw216,pw217,pw218,pw219]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (-23/32:ℚ) (-11/16:ℚ) pw59.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((-23/32:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw59 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw220 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.1)

private def gap26Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw220.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw220 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00011110001 : Fin 3 → ℚ := ![(181391/524288:ℚ), (2282239/4194304:ℚ), (492343/1048576:ℚ)]

private def mixed_00011110001 : ℚ := (35405/32768:ℚ)

private def form_00011110001 : CornerBilinear := cornerBilinearOf 1 shift_00011110001 mixed_00011110001

private theorem check_00011110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011110001) (cross:=mixed_00011110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011110001) (ps:=profiles) box_00011110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt40 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw206,pw37,pw60,pw138] (by decide +kernel) (gx:=gap25Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_0001111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001111000 :=
  adaptiveCornerCheck_split box_0001111000 false check_00011110000 check_00011110001

private def box_0001111001 : RayRectangle := box_000111100.half false true

private def pw221 := cornerPower qLo qHi (880531/16777216:ℚ) (93602453784,93602453790) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (15560595/16777216:ℚ) (8875272923274,8875272923284) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (11702381/16777216:ℚ) (5649883485597,5649883485622) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (7171987/16777216:ℚ) (2600287706076,2600287706103) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw19,pw13,![pw221,pw222,pw223,pw224]⟩

private def pw225 := cornerPower qLo qHi (530699/33554432:ℚ) (13984226872,13984226876) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (31987979/33554432:ℚ) (9270246490853,9270246490861) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (22537973/33554432:ℚ) (5321853891096,5321853891122) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (13113611/33554432:ℚ) (2255753099583,2255753099608) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw19,pw34,![pw225,pw226,pw227,pw228]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-5/8:ℚ) pw35.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw35 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001111001 : Fin 3 → ℚ := ![(226719/524288:ℚ), (2531543/4194304:ℚ), (866013/1048576:ℚ)]

private def mixed_0001111001 : ℚ := (26195/16384:ℚ)

private def form_0001111001 : CornerBilinear := cornerBilinearOf 1 shift_0001111001 mixed_0001111001

private theorem check_0001111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001111001) (cross:=mixed_0001111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001111001) (ps:=profiles) box_0001111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt42 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw206,pw37,pw14,pw90] (by decide +kernel) (gx:=gap27Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_000111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111100 :=
  adaptiveCornerCheck_split box_000111100 false check_0001111000 check_0001111001

private def box_000111101 : RayRectangle := box_00011110.half true true

private def box_0001111010 : RayRectangle := box_000111101.half false false

private def box_00011110100 : RayRectangle := box_0001111010.half true false

private theorem check_00011110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011110100 :=
  adaptiveCornerCheck_omitted (r:=box_00011110100) (main:=1) ![⟨(5924903518724,5924903518747),
    (8451144436577,8451144436606),
    (8031758343689,8031758343724)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1975308641971,1975308642033),
    (1316872427980,1316872428031)⟩,⟨(1709780940572,1709780940595),
    (5634096291049,5634096291111),
    (4761456152524,4761456152591)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00011110101 : RayRectangle := box_0001111010.half true true

private theorem check_00011110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011110101 :=
  adaptiveCornerCheck_omitted (r:=box_00011110101) (main:=1) ![⟨(5924903518724,5924903518747),
    (8451144436577,8451144436606),
    (8031758343689,8031758343724)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (0,0)⟩,⟨(1458978784957,1458978784979),
    (5354505562457,5354505562521),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001111010 :=
  adaptiveCornerCheck_split box_0001111010 true check_00011110100 check_00011110101

private def box_0001111011 : RayRectangle := box_000111101.half false true

private def box_00011110110 : RayRectangle := box_0001111011.half true false

private def pw229 := cornerPower qLo qHi (635593/33554432:ℚ) (18611865234,18611865238) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (33141449/33554432:ℚ) (9805628587655,9805628587660) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (23481655/33554432:ℚ) (5679331633495,5679331633519) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (11121353/33554432:ℚ) (1737257691198,1737257691221) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw211,pw32,![pw229,pw230,pw231,pw232]⟩

private def pw233 := cornerPower qLo qHi (70429/33554432:ℚ) (569472827,569472830) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (32576285/33554432:ℚ) (9541922165200,9541922165206) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (21949667/33554432:ℚ) (5103364781096,5103364781122) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (12653341/33554432:ℚ) (2131560019055,2131560019080) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw19,pw32,![pw233,pw234,pw235,pw236]⟩

private def pw237 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.1)

private def gap28Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw237.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw237 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00011110110 : Fin 3 → ℚ := ![(309083/524288:ℚ), (12083275/16777216:ℚ), (705779/262144:ℚ)]

private def mixed_00011110110 : ℚ := (67377/16384:ℚ)

private def form_00011110110 : CornerBilinear := cornerBilinearOf 1 shift_00011110110 mixed_00011110110

private theorem check_00011110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011110110) (cross:=mixed_00011110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011110110) (ps:=profiles) box_00011110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt45 pt44 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw220,pw37,pw36,pw138] (by decide +kernel) (gx:=gap27Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_00011110111 : RayRectangle := box_0001111011.half true true

private def box_000111101110 : RayRectangle := box_00011110111.half true false

private def pw238 := cornerPower qLo qHi (92691/8388608:ℚ) (7920989282,7920989286) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (8350227/8388608:ℚ) (9927579179389,9927579179393) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (5805549/8388608:ℚ) (5580191775678,5580191775703) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (2714131/8388608:ℚ) (1672147991644,1672147991667) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw211,pw89,![pw238,pw239,pw240,pw241]⟩

private def pw242 := cornerPower qLo qHi (7911/8388608:ℚ) (160236593,160236596) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (8249625/8388608:ℚ) (9738677829738,9738677829743) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (5381863/8388608:ℚ) (4948652610349,4948652610375) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (3137817/8388608:ℚ) (2104370896983,2104370897008) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw19,pw89,![pw242,pw243,pw244,pw245]⟩

private def pw246 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.1)

private def pw247 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.1)

private def gap29Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw247.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw247 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000111101110 : Fin 3 → ℚ := ![(202231/262144:ℚ), (14246979/16777216:ℚ), (1787631/262144:ℚ)]

private def mixed_000111101110 : ℚ := (40689/4096:ℚ)

private def form_000111101110 : CornerBilinear := cornerBilinearOf 1 shift_000111101110 mixed_000111101110

private theorem check_000111101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000111101110) (cross:=mixed_000111101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000111101110) (ps:=profiles) box_000111101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt47 pt46 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw237,pw37,pw36,pw138] (by decide +kernel) (gx:=gap27Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_000111101111 : RayRectangle := box_00011110111.half true true

private theorem check_000111101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111101111 :=
  adaptiveCornerCheck_omitted (r:=box_000111101111) (main:=1) ![⟨(5129342821721,5129342821747),
    (8031758343689,8031758343724),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4572473707,4572473710),
    (877914951986,877914952028),
    (0,0)⟩,⟨(1907352913248,1907352913272),
    (5770253977045,5770253977105),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00011110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011110111 :=
  adaptiveCornerCheck_split box_00011110111 true check_000111101110 check_000111101111

private theorem check_0001111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001111011 :=
  adaptiveCornerCheck_split box_0001111011 true check_00011110110 check_00011110111

private theorem check_000111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111101 :=
  adaptiveCornerCheck_split box_000111101 false check_0001111010 check_0001111011

private theorem check_00011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011110 :=
  adaptiveCornerCheck_split box_00011110 true check_000111100 check_000111101

private def box_00011111 : RayRectangle := box_0001111.half false true

private def box_000111110 : RayRectangle := box_00011111.half true false

private def pw248 := cornerPower qLo qHi (213877/16777216:ℚ) (9935736883,9935736887) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (15514763/16777216:ℚ) (8833875922999,8833875923009) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (9651061/16777216:ℚ) (4162741486368,4162741486396) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (8174731/16777216:ℚ) (3199640054067,3199640054094) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw38,pw34,![pw248,pw249,pw250,pw251]⟩

private def shift_000111110 : Fin 3 → ℚ := ![(402935/524288:ℚ), (3412623/4194304:ℚ), (1091709/524288:ℚ)]

private def mixed_000111110 : ℚ := (473041/131072:ℚ)

private def form_000111110 : CornerBilinear := cornerBilinearOf 1 shift_000111110 mixed_000111110

private theorem check_000111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000111110) (cross:=mixed_000111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000111110) (ps:=profiles) box_000111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt44 pt36 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw220,pw16,pw36,pw91] (by decide +kernel) (gx:=gap3Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_000111111 : RayRectangle := box_00011111.half true true

private def box_0001111110 : RayRectangle := box_000111111.half false false

private def pw252 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw253 := cornerPower qLo qHi (217397/33554432:ℚ) (3398719789,3398719792) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (33337035/33554432:ℚ) (9897506068722,9897506068726) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (21188917/33554432:ℚ) (4825877487527,4825877487554) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (12365515/33554432:ℚ) (2055223370690,2055223370715) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw19,pw252,![pw253,pw254,pw255,pw256]⟩

private def pw257 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.1)

private def pw258 := cornerPower qLo qHi (3625/8388608:ℚ) (46513696,46513699) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (7867945/8388608:ℚ) (9034263148853,9034263148862) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (5239255/8388608:ℚ) (4742435021152,4742435021179) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (3673641/8388608:ℚ) (2701738090779,2701738090805) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw257,pw34,![pw258,pw259,pw260,pw261]⟩

private def pw262 := cornerPower qLo qHi (436295/16777216:ℚ) (30756015633,30756015637) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (16340921/16777216:ℚ) (9590973582210,9590973582216) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (9873479/16777216:ℚ) (4315815564483,4315815564510) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (6903737/16777216:ℚ) (2447833893810,2447833893836) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw257,pw252,![pw262,pw263,pw264,pw265]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-9/16:ℚ) pw133.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-9/16:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw133 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap31Cap : ℚ := 4*(pw32.cert.values.hi)

private theorem gap31 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_uniform pw32 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0001111110 : Fin 3 → ℚ := ![(393383/1048576:ℚ), (10007889/16777216:ℚ), (-272365/262144:ℚ)]

private def mixed_0001111110 : ℚ := (-69497/32768:ℚ)

private def form_0001111110 : CornerBilinear := cornerBilinearOf 1 shift_0001111110 mixed_0001111110

private theorem check_0001111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001111110) (cross:=mixed_0001111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001111110) (ps:=profiles) box_0001111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt50 pt51 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw237,pw37,pw59,pw102] (by decide +kernel) (gx:=gap30Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_0001111111 : RayRectangle := box_000111111.half false true

private def pw266 := cornerPower qLo qHi (829865/16777216:ℚ) (85210817891,85210817897) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (15947351/16777216:ℚ) (9227438254679,9227438254687) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (9218473/16777216:ℚ) (3870911239871,3870911239898) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (7558743/16777216:ℚ) (2826015458982,2826015459010) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw38,pw252,![pw266,pw267,pw268,pw269]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (-9/16:ℚ) (-1/2:ℚ) pw46.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((-9/16:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001111111 : Fin 3 → ℚ := ![(65359/262144:ℚ), (4410183/8388608:ℚ), (-367811/131072:ℚ)]

private def mixed_0001111111 : ℚ := (-172443/32768:ℚ)

private def form_0001111111 : CornerBilinear := cornerBilinearOf 1 shift_0001111111 mixed_0001111111

private theorem check_0001111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001111111) (cross:=mixed_0001111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001111111) (ps:=profiles) box_0001111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt52 pt49 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw220,pw37,pw35,pw46] (by decide +kernel) (gx:=gap32Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private theorem check_000111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111111 :=
  adaptiveCornerCheck_split box_000111111 false check_0001111110 check_0001111111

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

private def box_00100 : RayRectangle := box_0010.half true false

private def box_001000 : RayRectangle := box_00100.half false false

private def box_0010000 : RayRectangle := box_001000.half true false

private def box_00100000 : RayRectangle := box_0010000.half false false

private def pw270 := cornerPower qLo qHi (1884013/33554432:ℚ) (104169671527,104169671534) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (35438445/33554432:ℚ) (10904427363664,10904427363673) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (31670419/33554432:ℚ) (9124806221900,9124806221908) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw0,pw252,![pw270,pw271,pw272,pw270]⟩

private def pw273 := cornerPower qLo qHi (65309/33554432:ℚ) (505266298,505266302) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (37683427/33554432:ℚ) (12019403148215,12019403148232) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (29425437/33554432:ℚ) (8121091254470,8121091254485) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw273,pw274,pw275,pw273]⟩

private def pw276 := cornerPower qLo qHi (283497/16777216:ℚ) (15530117480,15530117484) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (17060713/16777216:ℚ) (10269143387502,10269143387507) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (14396567/16777216:ℚ) (7846245298426,7846245298441) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (2380649/16777216:ℚ) (452806783047,452806783060) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw49,pw252,![pw276,pw277,pw278,pw279]⟩

private def pw280 := cornerPower qLo qHi (1207189/33554432:ℚ) (51446326771,51446326775) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (36541547/33554432:ℚ) (11447280271894,11447280271907) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (26373013/33554432:ℚ) (6826978667474,6826978667495) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (2987115/33554432:ℚ) (216271924030,216271924038) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw49,pw13,![pw280,pw281,pw282,pw283]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw58.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw58 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap34Cap : ℚ := 4*(pw34.cert.values.hi)

private theorem gap34 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_uniform pw34 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00100000 : Fin 3 → ℚ := ![(780133/2097152:ℚ), (8125077/16777216:ℚ), (774471/1048576:ℚ)]

private def mixed_00100000 : ℚ := (175139/262144:ℚ)

private def form_00100000 : CornerBilinear := cornerBilinearOf 1 shift_00100000 mixed_00100000

private theorem check_00100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100000) (cross:=mixed_00100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100000) (ps:=profiles) box_00100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt55 pt56 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw220,pw17,pw16,pw178] (by decide +kernel) (gx:=gap33Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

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

private def pw284 := cornerPower qLo qHi (2321831/33554432:ℚ) (145067934486,145067934493) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (39621209/33554432:ℚ) (13013651036462,13013651036488) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (27487655/33554432:ℚ) (7289922485539,7289922485557) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw0,pw72,![pw284,pw285,pw286,pw284]⟩

private def pw287 := cornerPower qLo qHi (1360537/16777216:ℚ) (186548083989,186548083997) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (17513831/16777216:ℚ) (10704771348428,10704771348436) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (11846297/16777216:ℚ) (5760405812525,5760405812550) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (2833767/16777216:ℚ) (596822362219,596822362234) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw287,pw288,pw289,pw290]⟩

private def pw291 := cornerPower qLo qHi (2843971/16777216:ℚ) (600232149719,600232149733) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (18127549/16777216:ℚ) (11305379836681,11305379836693) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (11232579/16777216:ℚ) (5294628308729,5294628308755) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (1350333/16777216:ℚ) (184335421529,184335421537) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw3,pw72,![pw291,pw292,pw293,pw294]⟩

private def gap35Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw187.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw187 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010001 : Fin 3 → ℚ := ![(2248885/4194304:ℚ), (11186753/16777216:ℚ), (-1500377/1048576:ℚ)]

private def mixed_0010001 : ℚ := (-355173/262144:ℚ)

private def form_0010001 : CornerBilinear := cornerBilinearOf 1 shift_0010001 mixed_0010001

private theorem check_0010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010001) (cross:=mixed_0010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010001) (ps:=profiles) box_0010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt58 pt59 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw158,pw74,pw15,pw158] (by decide +kernel) (gx:=gap0Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private theorem check_001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 true check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half false true

private def box_0010010 : RayRectangle := box_001001.half true false

private def box_00100100 : RayRectangle := box_0010010.half false false

private def box_001001000 : RayRectangle := box_00100100.half true false

private theorem check_001001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000 :=
  adaptiveCornerCheck_omitted (r:=box_001001000) (main:=1) ![⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩,⟨(1339159542896,1339159542917),
    (5634096291049,5634096291111),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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

private def box_001001010000 : RayRectangle := box_00100101000.half true false

private def box_0010010100000 : RayRectangle := box_001001010000.half false false

private def box_00100101000000 : RayRectangle := box_0010010100000.half true false

private theorem check_00100101000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100101000000 :=
  adaptiveCornerCheck_omitted (r:=box_00100101000000) (main:=1) ![⟨(4560896427484,4560896427511),
    (7596218781107,7596218781148),
    (7371682281898,7371682281942)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1524157901,1524157904),
    (0,0),
    (585276634656,585276634690)⟩,⟨(2218384952891,2218384952916),
    (5904169184603,5904169184663),
    (5565135346622,5565135346685)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100101000001 : RayRectangle := box_0010010100000.half true true

private theorem check_00100101000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100101000001 :=
  adaptiveCornerCheck_omitted (r:=box_00100101000001) (main:=1) ![⟨(4560896427484,4560896427511),
    (7596218781107,7596218781148),
    (7371682281898,7371682281942)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8694593040,8694593044),
    (585276634656,585276634690),
    (877914951986,877914952028)⟩,⟨(2147774384999,2147774385024),
    (5837484050566,5837484050626),
    (5495562684031,5495562684094)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010010100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010100000 :=
  adaptiveCornerCheck_split box_0010010100000 true check_00100101000000 check_00100101000001

private def box_0010010100001 : RayRectangle := box_001001010000.half false true

private def pw295 := cornerPower qLo qHi (19/32:ℚ) (4376936354876,4376936354903) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (260807/16777216:ℚ) (13606699063,13606699067) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (16516409/16777216:ℚ) (9754735362795,9754735362800) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (10222279/16777216:ℚ) (4559951106131,4559951106159) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (6554937/16777216:ℚ) (2254734331912,2254734331938) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw295,pw252,![pw296,pw297,pw298,pw299]⟩

private def pw300 := cornerPower qLo qHi (806417/33554432:ℚ) (27142148631,27142148635) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (33272303/33554432:ℚ) (9867062886999,9867062887002) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (20205073/33554432:ℚ) (4475581338562,4475581338589) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (12825071/33554432:ℚ) (2177593608303,2177593608328) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw295,pw89,![pw300,pw301,pw302,pw303]⟩

private def pw304 := cornerPower qLo qHi (591171/16777216:ℚ) (49778149676,49778149681) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (16448189/16777216:ℚ) (9690952311534,9690952311539) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (9766211/16777216:ℚ) (4241736148707,4241736148735) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (6748861/16777216:ℚ) (2361370382608,2361370382634) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw257,pw89,![pw304,pw305,pw306,pw307]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (-19/32:ℚ) (-9/16:ℚ) pw133.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((-19/32:ℚ):ℝ) ((-9/16:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw133 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap37Cap : ℚ := 4*(pw246.cert.values.hi)

private theorem gap37 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_uniform pw246 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0010010100001 : Fin 3 → ℚ := ![(677/2048:ℚ), (4793529/8388608:ℚ), (-248345/131072:ℚ)]

private def mixed_0010010100001 : ℚ := (-24949/8192:ℚ)

private def form_0010010100001 : CornerBilinear := cornerBilinearOf 1 shift_0010010100001 mixed_0010010100001

private theorem check_0010010100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010010100001) (cross:=mixed_0010010100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010010100001) (ps:=profiles) box_0010010100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt62 pt52 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw220,pw37,pw35,pw90] (by decide +kernel) (gx:=gap36Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private theorem check_001001010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001010000 :=
  adaptiveCornerCheck_split box_001001010000 false check_0010010100000 check_0010010100001

private def box_001001010001 : RayRectangle := box_00100101000.half true true

private def box_0010010100010 : RayRectangle := box_001001010001.half false false

private theorem check_0010010100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010100010 :=
  adaptiveCornerCheck_omitted (r:=box_0010010100010) (main:=1) ![⟨(4560896427484,4560896427511),
    (7596218781107,7596218781148),
    (7371682281898,7371682281942)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(26083779124,26083779128),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩,⟨(2043448135087,2043448135112),
    (5770253977045,5770253977105),
    (5354505562457,5354505562521)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010010100011 : RayRectangle := box_001001010001.half false true

private def pw308 := cornerPower qLo qHi (1111383/33554432:ℚ) (45126947661,45126947666) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (33491625/33554432:ℚ) (9970349005660,9970349005663) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (19985751/33554432:ℚ) (4398826257982,4398826258010) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (12520105/33554432:ℚ) (2096095719211,2096095719236) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw295,pw32,![pw308,pw309,pw310,pw311]⟩

private def pw312 := cornerPower qLo qHi (1506389/33554432:ℚ) (73074747586,73074747592) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (33096619/33554432:ℚ) (9784614052463,9784614052468) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (19332181/33554432:ℚ) (4173020835787,4173020835814) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (13173675/33554432:ℚ) (2272150822833,2272150822859) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw257,pw32,![pw312,pw313,pw314,pw315]⟩

private def gap38Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw247.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw247 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010010100011 : Fin 3 → ℚ := ![(41861/131072:ℚ), (9495729/16777216:ℚ), (-405361/262144:ℚ)]

private def mixed_0010010100011 : ℚ := (-19081/8192:ℚ)

private def form_0010010100011 : CornerBilinear := cornerBilinearOf 1 shift_0010010100011 mixed_0010010100011

private theorem check_0010010100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010010100011) (cross:=mixed_0010010100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010010100011) (ps:=profiles) box_0010010100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt64 pt63 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw220,pw37,pw35,pw138] (by decide +kernel) (gx:=gap36Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private theorem check_001001010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001010001 :=
  adaptiveCornerCheck_split box_001001010001 false check_0010010100010 check_0010010100011

private theorem check_00100101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100101000 :=
  adaptiveCornerCheck_split box_00100101000 true check_001001010000 check_001001010001

private def box_00100101001 : RayRectangle := box_0010010100.half true true

private theorem check_00100101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100101001 :=
  adaptiveCornerCheck_omitted (r:=box_00100101001) (main:=1) ![⟨(4376936354876,4376936354903),
    (7596218781107,7596218781148),
    (7142184228789,7142184228836)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(1974967839573,1974967839597),
    (5904169184603,5904169184663),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010100 :=
  adaptiveCornerCheck_split box_0010010100 true check_00100101000 check_00100101001

private def box_0010010101 : RayRectangle := box_001001010.half false true

private def box_00100101010 : RayRectangle := box_0010010101.half true false

private def pw316 := cornerPower qLo qHi (1176263/16777216:ℚ) (148119343560,148119343567) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (16125241/16777216:ℚ) (9391110697352,9391110697359) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (9040583/16777216:ℚ) (3753188596947,3753188596975) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (7212345/16777216:ℚ) (2623517436753,2623517436780) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw38,pw32,![pw316,pw317,pw318,pw319]⟩

private def gap39Cap : ℚ := 4*(pw89.cert.values.hi)

private theorem gap39 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_uniform pw89 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00100101010 : Fin 3 → ℚ := ![(65359/262144:ℚ), (4410183/8388608:ℚ), (-160121/131072:ℚ)]

private def mixed_00100101010 : ℚ := (-58997/32768:ℚ)

private def form_00100101010 : CornerBilinear := cornerBilinearOf 1 shift_00100101010 mixed_00100101010

private theorem check_00100101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100101010) (cross:=mixed_00100101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100101010) (ps:=profiles) box_00100101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt65 pt53 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw206,pw37,pw103,pw102] (by decide +kernel) (gx:=gap32Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private def box_00100101011 : RayRectangle := box_0010010101.half true true

private def pw320 := cornerPower qLo qHi (1093327/16777216:ℚ) (131911392239,131911392245) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (16732465/16777216:ℚ) (9957756220645,9957756220649) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (9481935/16777216:ℚ) (4047715330608,4047715330635) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (6246705/16777216:ℚ) (2089016570144,2089016570169) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw257,pw34,![pw320,pw321,pw322,pw323]⟩

private def pw324 := cornerPower qLo qHi (3075163/33554432:ℚ) (226462524616,226462524625) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (32576421/33554432:ℚ) (9541985303480,9541985303486) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (17755227/33554432:ℚ) (3646522189584,3646522189611) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (13702053/33554432:ℚ) (2418278150252,2418278150278) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw38,pw34,![pw324,pw325,pw326,pw327]⟩

private def gap40Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw237.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw237 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100101011 : Fin 3 → ℚ := ![(244811/1048576:ℚ), (8717207/16777216:ℚ), (-537325/524288:ℚ)]

private def mixed_00100101011 : ℚ := (-10593/8192:ℚ)

private def form_00100101011 : CornerBilinear := cornerBilinearOf 1 shift_00100101011 mixed_00100101011

private theorem check_00100101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100101011) (cross:=mixed_00100101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100101011) (ps:=profiles) box_00100101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt67 pt66 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw206,pw37,pw103,pw90] (by decide +kernel) (gx:=gap32Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private theorem check_0010010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010101 :=
  adaptiveCornerCheck_split box_0010010101 true check_00100101010 check_00100101011

private theorem check_001001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001010 :=
  adaptiveCornerCheck_split box_001001010 false check_0010010100 check_0010010101

private def box_001001011 : RayRectangle := box_00100101.half true true

private theorem check_001001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001011 :=
  adaptiveCornerCheck_omitted (r:=box_001001011) (main:=1) ![⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(1840611287094,1840611287117),
    (6165745954114,6165745954171),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100101 :=
  adaptiveCornerCheck_split box_00100101 true check_001001010 check_001001011

private theorem check_0010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010 :=
  adaptiveCornerCheck_split box_0010010 false check_00100100 check_00100101

private def box_0010011 : RayRectangle := box_001001.half true true

private theorem check_0010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010011 :=
  adaptiveCornerCheck_omitted (r:=box_0010011) (main:=1) ![⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(704262036380,704262036395),
    (5634096291049,5634096291111),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_split box_001001 true check_0010010 check_0010011

private theorem check_00100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 false check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half true true

private def box_001010 : RayRectangle := box_00101.half false false

private def pw328 := cornerPower qLo qHi (518045/2097152:ℚ) (1090214194374,1090214194394) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (2627683/2097152:ℚ) (14296709120434,14296709120471) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (1566621/2097152:ℚ) (6298529896947,6298529896970) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw0,pw38,![pw328,pw329,pw330,pw328]⟩

private def pw331 := cornerPower qLo qHi (12140117/33554432:ℚ) (1996164056487,1996164056511) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (38191531/33554432:ℚ) (12277278773192,12277278773212) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (20528725/33554432:ℚ) (4589740771264,4589740771291) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (3751509/33554432:ℚ) (310340604979,310340604989) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw3,pw38,![pw331,pw332,pw333,pw334]⟩

private def gap41Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw131.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw131 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw335 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.1)

private def shift_001010 : Fin 3 → ℚ := ![(1313479/4194304:ℚ), (4449487/8388608:ℚ), (-3713729/4194304:ℚ)]

private def mixed_001010 : ℚ := (-242643/524288:ℚ)

private def form_001010 : CornerBilinear := cornerBilinearOf 1 shift_001010 mixed_001010

private theorem check_001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001010) (cross:=mixed_001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001010) (ps:=profiles) box_001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt69 pt60 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw335,pw65,pw131] (by decide +kernel) (gx:=gap0Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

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

private def pw336 := cornerPower qLo qHi (5412309/8388608:ℚ) (4993097414628,4993097414655) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (11364907/8388608:ℚ) (16181489376758,16181489376813) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw336,pw337,pw336,pw336]⟩

private def pw338 := cornerPower qLo qHi (26152489/33554432:ℚ) (6736722064937,6736722064958) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (40956375/33554432:ℚ) (13715535546106,13715535546138) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (17763881/33554432:ℚ) (3649339601954,3649339601981) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw338,pw339,pw340,pw340]⟩

private def gap42Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw46.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw341 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_00110 : Fin 3 → ℚ := ![(994763/4194304:ℚ), (282839/524288:ℚ), (-1894833/2097152:ℚ)]

private def mixed_00110 : ℚ := (-40741/131072:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 1 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt69 pt71 pt70 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw341,pw14,pw48] (by decide +kernel) (gx:=gap0Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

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

private def pw342 := cornerPower qLo qHi (18449213/33554432:ℚ) (3874994114879,3874994114906) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (23493827/33554432:ℚ) (5683998391656,5683998391681) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (43615037/33554432:ℚ) (15153243423949,15153243423995) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw72,pw0,![pw342,pw342,pw343,pw344]⟩

private def pw345 := cornerPower qLo qHi (5079219/33554432:ℚ) (501655198672,501655198685) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (21856435/33554432:ℚ) (5069050691534,5069050691560) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (20086605/33554432:ℚ) (4434060792023,4434060792051) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (30245043/33554432:ℚ) (8482522686496,8482522686508) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw72,pw38,![pw345,pw346,pw347,pw348]⟩

private def pw349 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.1)

private def shift_01000 : Fin 3 → ℚ := ![(-17361/524288:ℚ), (4153249/16777216:ℚ), (-5241321/8388608:ℚ)]

private def mixed_01000 : ℚ := (-259935/2097152:ℚ)

private def form_01000 : CornerBilinear := cornerBilinearOf 1 shift_01000 mixed_01000

private theorem check_01000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01000) (cross:=mixed_01000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01000) (ps:=profiles) box_01000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt13 pt73 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw59,pw60,pw65,pw349] (by decide +kernel) (gx:=gap14Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_01001 : RayRectangle := box_0100.half true true

private def pw350 := cornerPower qLo qHi (674221/4194304:ℚ) (551779329078,551779329092) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (3520083/4194304:ℚ) (7574836404473,7574836404490) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (1722797/4194304:ℚ) (2440785424621,2440785424647) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (2471507/4194304:ℚ) (4324512818737,4324512818764) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw72,pw252,![pw350,pw351,pw352,pw353]⟩

private def gap43Cap : ℚ := 4*(pw72.cert.values.hi)

private theorem gap43 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_uniform pw72 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw354 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_01001 : Fin 3 → ℚ := ![(230133/2097152:ℚ), (3824705/8388608:ℚ), (-218145/1048576:ℚ)]

private def mixed_01001 : ℚ := (339219/2097152:ℚ)

private def form_01001 : CornerBilinear := cornerBilinearOf 1 shift_01001 mixed_01001

private theorem check_01001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01001) (cross:=mixed_01001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01001) (ps:=profiles) box_01001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt53 pt74 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw354,pw16,pw14,pw15] (by decide +kernel) (gx:=gap14Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private theorem check_0100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_split box_0100 true check_01000 check_01001

private def box_0101 : RayRectangle := box_010.half false true

private def pw355 := cornerPower qLo qHi (3666851/8388608:ℚ) (2693827655207,2693827655234) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (4721757/8388608:ℚ) (4021750508634,4021750508662) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (12055459/8388608:ℚ) (17767316816568,17767316816640) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw252,pw0,![pw355,pw355,pw356,pw357]⟩

private def pw358 := cornerPower qLo qHi (156035/524288:ℚ) (1464732535024,1464732535046) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (368253/524288:ℚ) (5712540723943,5712540723967) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw252,pw252,![pw358,pw359,pw358,pw359]⟩

private def gap44Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap44 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap45Cap : ℚ := 4*(pw38.cert.values.hi)

private theorem gap45 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_uniform pw38 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw360 := cornerPower (2-qHi) (2-qLo) (16/23:ℚ) (8601750288023,8601750288059) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.1)

private def shift_0101 : Fin 3 → ℚ := ![(-49771/524288:ℚ), (106109/262144:ℚ), (-1969107/4194304:ℚ)]

private def mixed_0101 : ℚ := (-810663/4194304:ℚ)

private def form_0101 : CornerBilinear := cornerBilinearOf 1 shift_0101 mixed_0101

private theorem check_0101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101) (cross:=mixed_0101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101) (ps:=profiles) box_0101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt73 pt75 pt76 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw133,pw65,pw36,pw360] (by decide +kernel) (gx:=gap44Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private theorem check_010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def box_011000 : RayRectangle := box_01100.half true false

private def box_0110000 : RayRectangle := box_011000.half true false

private def box_01100000 : RayRectangle := box_0110000.half false false

private def box_011000000 : RayRectangle := box_01100000.half true false

private def pw361 := cornerPower qLo qHi (1719627/16777216:ℚ) (270407888674,270407888684) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (15057589/16777216:ℚ) (8424867834601,8424867834613) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (8011083/16777216:ℚ) (3098714789517,3098714789544) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (8766133/16777216:ℚ) (3574211965553,3574211965581) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw92,pw252,![pw361,pw362,pw363,pw364]⟩

private def pw365 := cornerPower qLo qHi (2490381/16777216:ℚ) (486330285366,486330285379) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (15335411/16777216:ℚ) (8672567103134,8672567103146) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (7733261/16777216:ℚ) (2930126747416,2930126747443) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (7995379/16777216:ℚ) (3089092675217,3089092675244) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw92,pw34,![pw365,pw366,pw367,pw368]⟩

private def gap46Cap : ℚ := 4*(pw32.cert.values.hi)

private theorem gap46 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_uniform pw32 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_011000000 : Fin 3 → ℚ := ![(79407/524288:ℚ), (3999695/8388608:ℚ), (-871157/1048576:ℚ)]

private def mixed_011000000 : ℚ := (-126075/131072:ℚ)

private def form_011000000 : CornerBilinear := cornerBilinearOf 1 shift_011000000 mixed_011000000

private theorem check_011000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011000000) (cross:=mixed_011000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011000000) (ps:=profiles) box_011000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt68 pt78 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw178,pw37,pw133,pw91] (by decide +kernel) (gx:=gap10Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel) hx hy)

private def box_011000001 : RayRectangle := box_01100000.half true true

private def pw369 := cornerPower qLo qHi (4583859/33554432:ℚ) (426354029845,426354029857) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (33164877/33554432:ℚ) (9816617328449,9816617328454) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (17166771/33554432:ℚ) (3456836104757,3456836104784) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (12193357/33554432:ℚ) (2010056759687,2010056759712) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw38,pw13,![pw369,pw370,pw371,pw372]⟩

private def pw373 := cornerPower qLo qHi (3288609/16777216:ℚ) (755631241444,755631241460) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (15585759/16777216:ℚ) (8898032255103,8898032255113) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (7482913/16777216:ℚ) (2781212464507,2781212464534) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (7197151/16777216:ℚ) (2614762947374,2614762947401) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw92,pw13,![pw373,pw374,pw375,pw376]⟩

private def gap47Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw220.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw220 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011000001 : Fin 3 → ℚ := ![(279313/2097152:ℚ), (7939393/16777216:ℚ), (-101395/131072:ℚ)]

private def mixed_011000001 : ℚ := (-5485/8192:ℚ)

private def form_011000001 : CornerBilinear := cornerBilinearOf 1 shift_011000001 mixed_011000001

private theorem check_011000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011000001) (cross:=mixed_011000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011000001) (ps:=profiles) box_011000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt80 pt79 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw163,pw37,pw91,pw46] (by decide +kernel) (gx:=gap10Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel) hx hy)

private theorem check_01100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100000 :=
  adaptiveCornerCheck_split box_01100000 true check_011000000 check_011000001

private def box_01100001 : RayRectangle := box_0110000.half false true

private def pw377 := cornerPower qLo qHi (8678721/33554432:ℚ) (1172629383181,1172629383200) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (29070015/33554432:ℚ) (7966168507210,7966168507225) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (12873025/33554432:ℚ) (2190512799642,2190512799667) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (16487103/33554432:ℚ) (3242438823578,3242438823605) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw72,pw13,![pw377,pw378,pw379,pw380]⟩

private def shift_01100001 : Fin 3 → ℚ := ![(71319/1048576:ℚ), (1868605/4194304:ℚ), (-1481779/2097152:ℚ)]

private def mixed_01100001 : ℚ := (-146989/262144:ℚ)

private def form_01100001 : CornerBilinear := cornerBilinearOf 1 shift_01100001 mixed_01100001

private theorem check_01100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100001) (cross:=mixed_01100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100001) (ps:=profiles) box_01100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt78 pt81 pt75 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw354,pw33,pw46,pw103] (by decide +kernel) (gx:=gap13Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private theorem check_0110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000 :=
  adaptiveCornerCheck_split box_0110000 false check_01100000 check_01100001

private def box_0110001 : RayRectangle := box_011000.half true true

private def box_01100010 : RayRectangle := box_0110001.half false false

private def box_011000100 : RayRectangle := box_01100010.half false false

private theorem check_011000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000100 :=
  adaptiveCornerCheck_omitted (r:=box_011000100) (main:=1) ![⟨(3009222285514,3009222285541),
    (6666666666663,6666666666715),
    (6165745954114,6165745954171)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(1840611287094,1840611287117),
    (6165745954114,6165745954171),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_011000101 : RayRectangle := box_01100010.half false true

private def pw381 := cornerPower qLo qHi (86965/524288:ℚ) (579925189426,579925189440) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (502859/524288:ℚ) (9359973746844,9359973746851) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (250805/524288:ℚ) (3107717623784,3107717623811) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (207947/524288:ℚ) (2309147664510,2309147664536) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw80,pw13,![pw381,pw382,pw383,pw384]⟩

private def pw385 := cornerPower qLo qHi (8813243/33554432:ℚ) (1201567989102,1201567989122) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (33129797/33554432:ℚ) (9800164989491,9800164989495) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (15104699/33554432:ℚ) (2822227762701,2822227762728) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (10061125/33554432:ℚ) (1482179530586,1482179530609) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw80,pw72,![pw385,pw386,pw387,pw388]⟩

private def pw389 := cornerPower qLo qHi (9882483/33554432:ℚ) (1440685084545,1440685084567) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (32060557/33554432:ℚ) (9303605756830,9303605756838) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (14076787/33554432:ℚ) (2523937974416,2523937974443) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (11089037/33554432:ℚ) (1729263513382,1729263513405) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw92,pw72,![pw389,pw390,pw391,pw392]⟩

private def gap48Cap : ℚ := cornerBlendUpper qHi (-7/16:ℚ) (-3/8:ℚ) pw101.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((-7/16:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw101 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011000101 : Fin 3 → ℚ := ![(23725/262144:ℚ), (7783207/16777216:ℚ), (-1554805/2097152:ℚ)]

private def mixed_011000101 : ℚ := (-28891/65536:ℚ)

private def form_011000101 : CornerBilinear := cornerBilinearOf 1 shift_011000101 mixed_011000101

private theorem check_011000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011000101) (cross:=mixed_011000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011000101) (ps:=profiles) box_011000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt83 pt84 pt81 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw37,pw46,pw90] (by decide +kernel) (gx:=gap48Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private theorem check_01100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100010 :=
  adaptiveCornerCheck_split box_01100010 false check_011000100 check_011000101

private def box_01100011 : RayRectangle := box_0110001.half false true

private def pw393 := cornerPower qLo qHi (1510455/4194304:ℚ) (1981465582002,1981465582027) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (3732425/4194304:ℚ) (8311737681114,8311737681128) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (1635273/4194304:ℚ) (2247190876034,2247190876060) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw72,pw72,![pw393,pw394,pw393,pw395]⟩

private def shift_01100011 : Fin 3 → ℚ := ![(95303/2097152:ℚ), (1874929/4194304:ℚ), (-1507075/2097152:ℚ)]

private def mixed_01100011 : ℚ := (-49827/131072:ℚ)

private def form_01100011 : CornerBilinear := cornerBilinearOf 1 shift_01100011 mixed_01100011

private theorem check_01100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100011) (cross:=mixed_01100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100011) (ps:=profiles) box_01100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt81 pt85 pt82 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw16,pw102,pw46] (by decide +kernel) (gx:=gap13Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private theorem check_0110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110001 :=
  adaptiveCornerCheck_split box_0110001 false check_01100010 check_01100011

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

private def pw396 := cornerPower qLo qHi (1869035/8388608:ℚ) (925741202289,925741202307) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (6519573/8388608:ℚ) (6706454305592,6706454305613) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (2917611/8388608:ℚ) (1875154761719,1875154761743) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (5470997/8388608:ℚ) (5079182693482,5079182693508) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw13,pw252,![pw396,pw397,pw398,pw399]⟩

private def pw400 := cornerPower qLo qHi (14365609/33554432:ℚ) (2606506688234,2606506688261) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (27577431/33554432:ℚ) (7327695264749,7327695264768) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (10171305/33554432:ℚ) (1507988029583,1507988029606) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (14994519/33554432:ℚ) (2789668597904,2789668597931) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw13,pw72,![pw400,pw401,pw402,pw403]⟩

private def gap49Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap49 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0111000 : Fin 3 → ℚ := ![(3695/524288:ℚ), (451169/1048576:ℚ), (-1447381/2097152:ℚ)]

private def mixed_0111000 : ℚ := (-199597/524288:ℚ)

private def form_0111000 : CornerBilinear := cornerBilinearOf 1 shift_0111000 mixed_0111000

private theorem check_0111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111000) (cross:=mixed_0111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111000) (ps:=profiles) box_0111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt86 pt87 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw15,pw90,pw48] (by decide +kernel) (gx:=gap22Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel) hx hy)

private def box_0111001 : RayRectangle := box_011100.half true true

private def pw404 := cornerPower qLo qHi (9559053/16777216:ℚ) (4100017349250,4100017349277) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (15606771/16777216:ℚ) (8917052827563,8917052827573) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (5364749/16777216:ℚ) (1641244729048,1641244729071) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (3023859/16777216:ℚ) (661510749326,661510749341) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw72,pw38,![pw404,pw405,pw406,pw407]⟩

private def pw408 := cornerPower qLo qHi (5382475/8388608:ℚ) (4949544557633,4949544557659) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (7200437/8388608:ℚ) (7849966085348,7849966085363) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (2236747/8388608:ℚ) (1230596750843,1230596750863) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (1957557/8388608:ℚ) (996190869928,996190869947) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw13,pw38,![pw408,pw409,pw410,pw411]⟩

private def shift_0111001 : Fin 3 → ℚ := ![(-3437/131072:ℚ), (3711877/8388608:ℚ), (-774953/1048576:ℚ)]

private def mixed_0111001 : ℚ := (-129825/524288:ℚ)

private def form_0111001 : CornerBilinear := cornerBilinearOf 1 shift_0111001 mixed_0111001

private theorem check_0111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111001) (cross:=mixed_0111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111001) (ps:=profiles) box_0111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt86 pt89 pt88 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw48,pw33,pw101,pw102] (by decide +kernel) (gx:=gap22Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private theorem check_011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011100 :=
  adaptiveCornerCheck_split box_011100 true check_0111000 check_0111001

private def box_011101 : RayRectangle := box_01110.half false true

private def pw412 := cornerPower qLo qHi (24015749/33554432:ℚ) (5885430616168,5885430616192) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (26315899/33554432:ℚ) (6803560381124,6803560381145) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (7238533/33554432:ℚ) (879543929557,879543929574) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (9538683/33554432:ℚ) (1362059393555,1362059393576) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw252,pw38,![pw412,pw413,pw414,pw415]⟩

private def gap50Cap : ℚ := 4*(pw34.cert.values.hi)

private theorem gap50 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_uniform pw34 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap51Cap : ℚ := 4*(pw72.cert.values.hi)

private theorem gap51 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_uniform pw72 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_011101 : Fin 3 → ℚ := ![(-103237/524288:ℚ), (106109/262144:ℚ), (-5640901/8388608:ℚ)]

private def mixed_011101 : ℚ := (24251/1048576:ℚ)

private def form_011101 : CornerBilinear := cornerBilinearOf 1 shift_011101 mixed_011101

private theorem check_011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011101) (cross:=mixed_011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011101) (ps:=profiles) box_011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt87 pt90 pt77 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw36,pw58,pw101,pw36] (by decide +kernel) (gx:=gap50Cap) (gy:=gap51Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel) hx hy)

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

private def pw416 := cornerPower qLo qHi (1789321/8388608:ℚ) (863947914491,863947914508) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (2404983/8388608:ℚ) (1380493580776,1380493580797) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (14372233/8388608:ℚ) (23475706682378,23475706682515) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw38,pw0,![pw416,pw416,pw417,pw418]⟩

private def pw419 := cornerPower qLo qHi (9883265/16777216:ℚ) (4322597329460,4322597329487) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (6893951/16777216:ℚ) (2442336690725,2442336690751) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (1494657/16777216:ℚ) (216524322031,216524322040) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (15282559/16777216:ℚ) (8625241684491,8625241684502) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw38,pw252,![pw419,pw420,pw421,pw422]⟩

private def pw423 := cornerPower (2-qHi) (2-qLo) (32/55:ℚ) (7986893704408,7986893704457) (HlawkaLower.criticalCornerPowers.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_100 : Fin 3 → ℚ := ![(-695841/4194304:ℚ), (106109/262144:ℚ), (-1969107/4194304:ℚ)]

private def mixed_100 : ℚ := (-1135085/4194304:ℚ)

private def form_100 : CornerBilinear := cornerBilinearOf 1 shift_100 mixed_100

private theorem check_100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100) (cross:=mixed_100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100) (ps:=profiles) box_100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt76 pt77 pt92 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw36,pw103,pw423] (by decide +kernel) (gx:=gap51Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private def box_101 : RayRectangle := box_10.half true true

private def pw424 := cornerPower qLo qHi (19498121/16777216:ℚ) (12689807782600,12689807782623) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (14056311/16777216:ℚ) (7554364717548,7554364717566) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (2720905/16777216:ℚ) (559589162386,559589162400) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw252,pw0,![pw424,pw425,pw426,pw426]⟩

private def pw427 := cornerPower qLo qHi (50875399/33554432:ℚ) (19341695924152,19341695924241) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (16233465/33554432:ℚ) (3163734604140,3163734604168) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (543751/33554432:ℚ) (14533247427,14533247431) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw38,pw0,![pw427,pw428,pw429,pw429]⟩

private def gap52Cap : ℚ := 4*(pw38.cert.values.hi)

private theorem gap52 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_uniform pw38 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw430 := cornerPower (2-qHi) (2-qLo) (32/49:ℚ) (8379130004937,8379130004978) (by decide +kernel)

private def shift_101 : Fin 3 → ℚ := ![(-695841/4194304:ℚ), (106109/262144:ℚ), (-6116393/8388608:ℚ)]

private def mixed_101 : ℚ := (-2098867/8388608:ℚ)

private def form_101 : CornerBilinear := cornerBilinearOf 1 shift_101 mixed_101

private theorem check_101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101) (cross:=mixed_101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101) (ps:=profiles) box_101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt77 pt94 pt93 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw430,pw65,pw118,pw33] (by decide +kernel) (gx:=gap51Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel) hx hy)

private theorem check_10 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 true check_100 check_101

private def box_11 : RayRectangle := box_1.half false true

private def pw431 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw432 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt96 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw431,pw431,pw431,pw432]⟩

private def pw433 := cornerPower qLo qHi (63526931/33554432:ℚ) (27501998785476,27501998785666) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (3581933/33554432:ℚ) (288402505129,288402505139) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw433,pw434,pw434,pw434]⟩

private def gap53Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap53 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw435 := cornerPower (2-qHi) (2-qLo) (32/61:ℚ) (7650940999994,7650941000050) (HlawkaLower.criticalCornerPowers.2.2.2.2.2.1.2.2.2.2.2.1)

private def pw436 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_11 : Fin 3 → ℚ := ![(-3057605/16777216:ℚ), (4835569/16777216:ℚ), (-2376251/4194304:ℚ)]

private def mixed_11 : ℚ := (-5468243/16777216:ℚ)

private def form_11 : CornerBilinear := cornerBilinearOf 1 shift_11 mixed_11

private theorem check_11 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11) (cross:=mixed_11)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11) (ps:=profiles) box_11 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt92 pt95 pt96 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw435,pw46,pw118,pw436] (by decide +kernel) (gx:=gap42Cap) (gy:=gap53Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel) hx hy)

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 false check_10 check_11

private theorem check_root : AdaptiveCornerCheck 1 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(69/440:ℚ), (173/440:ℚ), (9/20:ℚ), (0:ℚ)], ![(621/4000:ℚ), (1557/4000:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(69/440:ℚ), (367/990:ℚ), (1871/3960:ℚ), (0:ℚ)], ![(621/4000:ℚ), (367/1000:ℚ), (1871/4000:ℚ), (1/100:ℚ)], ![(133/990:ℚ), (173/440:ℚ), (1871/3960:ℚ), (0:ℚ)], ![(133/1000:ℚ), (1557/4000:ℚ), (1871/4000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(9/20:ℚ), (173/440:ℚ), (69/440:ℚ)], ![(2570128394551/5808000000000:ℚ), (50211045713647/127776000000000:ℚ), (21022129606231/127776000000000:ℚ)], ![(1871/3960:ℚ), (367/990:ℚ), (69/440:ℚ)], ![(531152530375451/1149984000000000:ℚ), (35760327525029/95832000000000:ℚ), (189707539324201/1149984000000000:ℚ)], ![(1871/3960:ℚ), (173/440:ℚ), (133/990:ℚ)], ![(532301084858579/1149984000000000:ℚ), (453556338774073/1149984000000000:ℚ), (13677214697279/95832000000000:ℚ)]]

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


end HlawkaExplicitHighZeroBox11000Ray1
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox1011Ray0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(247/1980:ℚ), (421/990:ℚ), (9/20:ℚ), (0:ℚ)],![(9/20:ℚ), (421/990:ℚ), (247/1980:ℚ)]⟩,
  ⟨![(247/2000:ℚ), (421/1000:ℚ), (891/2000:ℚ), (1/100:ℚ)],![(3719587329/8388608000:ℚ), (1777070519/4194304000:ℚ), (1114879633/8388608000:ℚ)]⟩,
  ⟨![(1/10:ℚ), (9/20:ℚ), (9/20:ℚ), (0:ℚ)],![(9/20:ℚ), (9/20:ℚ), (1/10:ℚ)]⟩,
  ⟨![(99/1000:ℚ), (891/2000:ℚ), (891/2000:ℚ), (1/100:ℚ)],![(1859797497/4194304000:ℚ), (3759655069/8388608000:ℚ), (909357937/8388608000:ℚ)]⟩,
  ⟨![(247/1980:ℚ), (17/40:ℚ), (1783/3960:ℚ), (0:ℚ)],![(1783/3960:ℚ), (17/40:ℚ), (247/1980:ℚ)]⟩,
  ⟨![(247/2000:ℚ), (1683/4000:ℚ), (1783/4000:ℚ), (1/100:ℚ)],![(465210407/1048576000:ℚ), (3552044981/8388608000:ℚ), (1114879763/8388608000:ℚ)]⟩,
  ⟨![(367/3960:ℚ), (3593/7920:ℚ), (3593/7920:ℚ), (0:ℚ)],![(3593/7920:ℚ), (3593/7920:ℚ), (367/3960:ℚ)]⟩,
  ⟨![(367/4000:ℚ), (3593/8000:ℚ), (3593/8000:ℚ), (1/100:ℚ)],![(1874924979/4194304000:ℚ), (3790215093/8388608000:ℚ), (848542949/8388608000:ℚ)]⟩,
  ⟨![(367/3960:ℚ), (17/40:ℚ), (191/396:ℚ), (0:ℚ)],![(191/396:ℚ), (17/40:ℚ), (367/3960:ℚ)]⟩,
  ⟨![(367/4000:ℚ), (1683/4000:ℚ), (191/400:ℚ), (1/100:ℚ)],![(398027719/838860800:ℚ), (3559694561/8388608000:ℚ), (848636249/8388608000:ℚ)]⟩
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

private def pw1 := cornerPower qLo qHi (14133727/16777216:ℚ) (7620415018892,7620415018909) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (19420705/16777216:ℚ) (12610043751361,12610043751384) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw4 := cornerPower qLo qHi (13361613/33554432:ℚ) (2323741190393,2323741190419) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (36970035/33554432:ℚ) (11660760458353,11660760458368) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (30138829/33554432:ℚ) (8435357119879,8435357119892) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (20660515/33554432:ℚ) (4636529538649,4636529538676) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (29671133/33554432:ℚ) (8228828693926,8228828693939) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (37437731/33554432:ℚ) (11895432218704,11895432218720) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (1508199/8388608:ℚ) (658925646831,658925646846) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (6880409/8388608:ℚ) (7304211337606,7304211337625) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (5702503/8388608:ℚ) (5424024554445,5424024554470) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw16 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.1)

private def pw17 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw18 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.1)

private def shift_0000 : Fin 3 → ℚ := ![(565799/8388608:ℚ), (1337913/8388608:ℚ), (-5960989/8388608:ℚ)]

private def mixed_0000 : ℚ := (139061/2097152:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 0 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half false false

private def box_000100 : RayRectangle := box_00010.half true false

private def pw19 := cornerPower qLo qHi (6206277/33554432:ℚ) (689209550240,689209550256) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (35736763/33554432:ℚ) (11050272977830,11050272977841) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (31372101/33554432:ℚ) (8988953424822,8988953424832) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw19,pw20,pw21,pw19]⟩

private def pw22 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw23 := cornerPower qLo qHi (1189453/4194304:ℚ) (1356844327531,1356844327552) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (4053427/4194304:ℚ) (9472901944607,9472901944614) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (3286605/4194304:ℚ) (6794113984784,6794113984805) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (2238029/4194304:ℚ) (3695144537562,3695144537590) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw22,pw3,![pw23,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (1314911/16777216:ℚ) (176730359453,176730359461) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (15462305/16777216:ℚ) (8786581822512,8786581822522) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (13897823/16777216:ℚ) (7419808076302,7419808076320) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (5509215/16777216:ℚ) (1711844488639,1711844488662) (by decide +kernel)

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

private def pw34 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw35 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def pw36 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def shift_000100 : Fin 3 → ℚ := ![(2600473/16777216:ℚ), (887383/4194304:ℚ), (-117681/262144:ℚ)]

private def mixed_000100 : ℚ := (134767/524288:ℚ)

private def form_000100 : CornerBilinear := cornerBilinearOf 0 shift_000100 mixed_000100

private theorem check_000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100) (cross:=mixed_000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100) (ps:=profiles) box_000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw18,pw35,pw36] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_000101 : RayRectangle := box_00010.half true true

private def box_0001010 : RayRectangle := box_000101.half true false

private def pw37 := cornerPower qLo qHi (352331/4194304:ℚ) (197261121080,197261121088) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (4366261/4194304:ℚ) (10657547081387,10657547081395) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (4022347/4194304:ℚ) (9358037770111,9358037770118) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw31,![pw37,pw38,pw39,pw37]⟩

private def pw40 := cornerPower qLo qHi (91511/33554432:ℚ) (862417900,862417903) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (29451639/33554432:ℚ) (8132555830072,8132555830087) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (29268617/33554432:ℚ) (8052600188631,8052600188646) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (8297097/33554432:ℚ) (1091961062856,1091961062875) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw22,pw31,![pw40,pw41,pw42,pw43]⟩

private def pw44 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw45 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw45.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw46 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def pw47 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw48 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def pw49 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0001010 : Fin 3 → ℚ := ![(7232783/16777216:ℚ), (1950441/4194304:ℚ), (1374707/2097152:ℚ)]

private def mixed_0001010 : ℚ := (83287/65536:ℚ)

private def form_0001010 : CornerBilinear := cornerBilinearOf 0 shift_0001010 mixed_0001010

private theorem check_0001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001010) (cross:=mixed_0001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001010) (ps:=profiles) box_0001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt7 pt6 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw47,pw48,pw49] (by decide +kernel) (gx:=gap1Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_0001011 : RayRectangle := box_000101.half true true

private def box_00010110 : RayRectangle := box_0001011.half false false

private def box_000101100 : RayRectangle := box_00010110.half true false

private def pw50 := cornerPower qLo qHi (1244369/33554432:ℚ) (53980205228,53980205233) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (34407215/33554432:ℚ) (10405800713306,10405800713311) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (32701649/33554432:ℚ) (9600188062204,9600188062210) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw0,pw44,![pw50,pw51,pw52,pw50]⟩

private def pw53 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw54 := cornerPower qLo qHi (554757/16777216:ℚ) (45006724875,45006724880) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (16222459/16777216:ℚ) (9481006812070,9481006812076) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (15234821/16777216:ℚ) (8582577714044,8582577714056) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (2651909/16777216:ℚ) (537266072216,537266072229) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw53,pw31,![pw54,pw55,pw56,pw57]⟩

private def pw58 := cornerPower qLo qHi (52513/33554432:ℚ) (357614030,357614033) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (31509793/33554432:ℚ) (9051564337365,9051564337374) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (31404767/33554432:ℚ) (9003792700315,9003792700324) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (4141791/33554432:ℚ) (363047756749,363047756760) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw53,pw44,![pw58,pw59,pw60,pw61]⟩

private def pw62 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw62.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw62 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw63 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def pw64 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.1)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw64.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw64 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw65 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (HlawkaLower.criticalCornerPowers.2.1.2.1)

private def pw66 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def pw67 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def shift_000101100 : Fin 3 → ℚ := ![(4685133/8388608:ℚ), (606261/1048576:ℚ), (2772313/1048576:ℚ)]

private def mixed_000101100 : ℚ := (103063/32768:ℚ)

private def form_000101100 : CornerBilinear := cornerBilinearOf 0 shift_000101100 mixed_000101100

private theorem check_000101100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101100) (cross:=mixed_000101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101100) (ps:=profiles) box_000101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt9 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw65,pw66,pw67,pw46] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_000101101 : RayRectangle := box_00010110.half true true

private def box_0001011010 : RayRectangle := box_000101101.half false false

private def box_00010110100 : RayRectangle := box_0001011010.half true false

private def pw68 := cornerPower qLo qHi (530597/33554432:ℚ) (13979967114,13979967118) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (34072411/33554432:ℚ) (10245772645453,10245772645458) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (33036453/33554432:ℚ) (9756436766019,9756436766024) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw63,![pw68,pw69,pw70,pw68]⟩

private def pw71 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw72 := cornerPower qLo qHi (534937/33554432:ℚ) (14161638551,14161638554) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (33019495/33554432:ℚ) (9748500316978,9748500316983) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (31992217/33554432:ℚ) (9272193200818,9272193200825) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (2632089/33554432:ℚ) (176971885954,176971885962) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw71,pw44,![pw72,pw73,pw74,pw75]⟩

private def pw76 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw77 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw71,pw63,![pw76,pw77,pw77,pw44]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw35.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw35 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw78 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.1)

private def pw79 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.1)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw79.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw80 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.1)

private def shift_00010110100 : Fin 3 → ℚ := ![(10965849/16777216:ℚ), (348407/524288:ℚ), (667969/131072:ℚ)]

private def mixed_00010110100 : ℚ := (178835/32768:ℚ)

private def form_00010110100 : CornerBilinear := cornerBilinearOf 0 shift_00010110100 mixed_00010110100

private theorem check_00010110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010110100) (cross:=mixed_00010110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010110100) (ps:=profiles) box_00010110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt12 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw80,pw67,pw65] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_00010110101 : RayRectangle := box_0001011010.half true true

private def box_000101101010 : RayRectangle := box_00010110101.half true false

private theorem check_000101101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000101101010 :=
  adaptiveCornerCheck_omitted (r:=box_000101101010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(26083779124,26083779128),
    (1316872427980,1316872428031),
    (877914951986,877914952028)⟩,⟨(99907920551,99907920557),
    (2504042796019,2504042796085),
    (877914951986,877914952028)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000101101011 : RayRectangle := box_00010110101.half true true

private theorem check_000101101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000101101011 :=
  adaptiveCornerCheck_omitted (r:=box_000101101011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(4572473707,4572473710),
    (877914951986,877914952028),
    (0,0)⟩,⟨(58612799235,58612799240),
    (2250731490695,2250731490759),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00010110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010110101 :=
  adaptiveCornerCheck_split box_00010110101 true check_000101101010 check_000101101011

private theorem check_0001011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001011010 :=
  adaptiveCornerCheck_split box_0001011010 true check_00010110100 check_00010110101

private def box_0001011011 : RayRectangle := box_000101101.half false true

private def pw81 := cornerPower qLo qHi (253531/16777216:ℚ) (13009975671,13009975675) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (15982171/16777216:ℚ) (9259391687875,9259391687883) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (16523685/16777216:ℚ) (9761547250745,9761547250749) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (795045/16777216:ℚ) (79614007923,79614007929) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw71,pw76,![pw81,pw82,pw83,pw84]⟩

private def pw85 := cornerPower qLo qHi (1313885/33554432:ℚ) (58837281355,58837281360) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (30674013/33554432:ℚ) (8673997252060,8673997252071) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (32240547/33554432:ℚ) (9386525812012,9386525812019) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (2880419/33554432:ℚ) (204156700987,204156700995) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw53,pw76,![pw85,pw86,pw87,pw88]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw62.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw62 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap9Cap : ℚ := 4*(pw63.cert.values.hi)

private theorem gap9 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_uniform pw63 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0001011011 : Fin 3 → ℚ := ![(4167809/16777216:ℚ), (241753/1048576:ℚ), (-1642009/524288:ℚ)]

private def mixed_0001011011 : ℚ := (-219373/65536:ℚ)

private def form_0001011011 : CornerBilinear := cornerBilinearOf 0 shift_0001011011 mixed_0001011011

private theorem check_0001011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001011011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001011011) (cross:=mixed_0001011011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001011011) (ps:=profiles) box_0001011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt15 pt11 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw67,pw67,pw45] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_000101101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000101101 :=
  adaptiveCornerCheck_split box_000101101 false check_0001011010 check_0001011011

private theorem check_00010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010110 :=
  adaptiveCornerCheck_split box_00010110 true check_000101100 check_000101101

private def box_00010111 : RayRectangle := box_0001011.half false true

private def pw89 := cornerPower qLo qHi (2950293/33554432:ℚ) (212061719057,212061719066) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (28116117/33554432:ℚ) (7555853319410,7555853319428) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (30604139/33554432:ℚ) (8642700898483,8642700898494) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (5438315/33554432:ℚ) (559019640397,559019640410) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw22,pw76,![pw89,pw90,pw91,pw92]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw32.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap11Cap : ℚ := 4*(pw44.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw44 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00010111 : Fin 3 → ℚ := ![(4008475/16777216:ℚ), (57593/262144:ℚ), (-421741/262144:ℚ)]

private def mixed_00010111 : ℚ := (-435383/262144:ℚ)

private def form_00010111 : CornerBilinear := cornerBilinearOf 0 shift_00010111 mixed_00010111

private theorem check_00010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010111) (cross:=mixed_00010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010111) (ps:=profiles) box_00010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt16 pt8 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw65,pw48,pw48,pw33] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_0001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001011 :=
  adaptiveCornerCheck_split box_0001011 false check_00010110 check_00010111

private theorem check_000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000101 :=
  adaptiveCornerCheck_split box_000101 true check_0001010 check_0001011

private theorem check_00010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_split box_00010 true check_000100 check_000101

private def box_00011 : RayRectangle := box_0001.half false true

private def pw93 := cornerPower qLo qHi (1627099/8388608:ℚ) (743137835701,743137835717) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (5821403/8388608:ℚ) (5604363647619,5604363647644) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (6761509/8388608:ℚ) (7105165101246,7105165101265) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (2567205/8388608:ℚ) (1530966765125,1530966765148) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw3,pw76,![pw93,pw94,pw95,pw96]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap13Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw97 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def pw98 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def shift_00011 : Fin 3 → ℚ := ![(1576307/8388608:ℚ), (636201/4194304:ℚ), (-2151567/4194304:ℚ)]

private def mixed_00011 : ℚ := (-75275/2097152:ℚ)

private def form_00011 : CornerBilinear := cornerBilinearOf 0 shift_00011 mixed_00011

private theorem check_00011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011) (cross:=mixed_00011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011) (ps:=profiles) box_00011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt17 pt3 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw97,pw48,pw35,pw98] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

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

private def box_0010000000 : RayRectangle := box_001000000.half false false

private def box_00100000000 : RayRectangle := box_0010000000.half true false

private theorem check_00100000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000000 :=
  adaptiveCornerCheck_omitted (r:=box_00100000000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(13717421123,13717421127),
    (0,0),
    (1316872427980,1316872428031)⟩,⟨(13717421123,13717421127),
    (1975308641971,1975308642033),
    (1316872427980,1316872428031)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100000001 : RayRectangle := box_0010000000.half true true

private theorem check_00100000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000001 :=
  adaptiveCornerCheck_omitted (r:=box_00100000001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000000 :=
  adaptiveCornerCheck_split box_0010000000 true check_00100000000 check_00100000001

private def box_0010000001 : RayRectangle := box_001000000.half false true

private def box_00100000010 : RayRectangle := box_0010000001.half true false

private def box_001000000100 : RayRectangle := box_00100000010.half true false

private def pw99 := cornerPower qLo qHi (843559/33554432:ℚ) (29150057534,29150057538) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (31776551/33554432:ℚ) (9173319480575,9173319480583) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (33235161/33554432:ℚ) (9849610795966,9849610795970) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (1253593/33554432:ℚ) (54615774985,54615774990) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw71,pw78,![pw99,pw100,pw101,pw102]⟩

private def pw103 := cornerPower qLo qHi (1681871/33554432:ℚ) (87019497398,87019497404) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (30517711/33554432:ℚ) (8604047848981,8604047848993) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (32396849/33554432:ℚ) (9458753042567,9458753042574) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (2512433/33554432:ℚ) (164391136637,164391136644) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw53,pw78,![pw103,pw104,pw105,pw106]⟩

private def pw107 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.1)

private def gap14Cap : ℚ := 4*(pw107.cert.values.hi)

private theorem gap14 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_uniform pw107 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_001000000100 : Fin 3 → ℚ := ![(4167809/16777216:ℚ), (241753/1048576:ℚ), (-4271/2048:ℚ)]

private def mixed_001000000100 : ℚ := (-31489/16384:ℚ)

private def form_001000000100 : CornerBilinear := cornerBilinearOf 0 shift_001000000100 mixed_001000000100

private theorem check_001000000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000000100) (cross:=mixed_001000000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000000100) (ps:=profiles) box_001000000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt19 pt16 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw48,pw67,pw65] (by decide +kernel) (gx:=gap8Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_001000000101 : RayRectangle := box_00100000010.half true true

private def pw108 := cornerPower qLo qHi (600309/16777216:ℚ) (51003190730,51003190735) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (15804661/16777216:ℚ) (9096921678490,9096921678499) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (16701195/16777216:ℚ) (9928277344139,9928277344142) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (448267/16777216:ℚ) (32104339286,32104339290) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw71,pw63,![pw108,pw109,pw110,pw111]⟩

private def pw112 := cornerPower qLo qHi (514637/8388608:ℚ) (119874293325,119874293332) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (7592525/8388608:ℚ) (8538180022853,8538180022865) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (8136115/8388608:ℚ) (9527151583827,9527151583833) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (533939/8388608:ℚ) (127078072829,127078072836) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw53,pw63,![pw112,pw113,pw114,pw115]⟩

private def pw116 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.1)

private def gap15Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw116.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw116 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001000000101 : Fin 3 → ℚ := ![(2005153/8388608:ℚ), (114941/524288:ℚ), (-389185/262144:ℚ)]

private def mixed_001000000101 : ℚ := (-9809/8192:ℚ)

private def form_001000000101 : CornerBilinear := cornerBilinearOf 0 shift_001000000101 mixed_001000000101

private theorem check_001000000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000000101) (cross:=mixed_001000000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000000101) (ps:=profiles) box_001000000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt21 pt20 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw48,pw67,pw65] (by decide +kernel) (gx:=gap8Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_00100000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000010 :=
  adaptiveCornerCheck_split box_00100000010 true check_001000000100 check_001000000101

private def box_00100000011 : RayRectangle := box_0010000001.half true true

private def box_001000000110 : RayRectangle := box_00100000011.half false false

private def box_0010000001100 : RayRectangle := box_001000000110.half true false

private def box_00100000011000 : RayRectangle := box_0010000001100.half false false

private theorem check_00100000011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000011000 :=
  adaptiveCornerCheck_omitted (r:=box_00100000011000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8908720203670,8908720203680),
    (9629511313651,9629511313660),
    (9535302314482,9535302314493)⟩,⟨(58612799235,58612799240),
    (1316872427980,1316872428031),
    (1669361864012,1669361864069)⟩,⟨(41152263373,41152263377),
    (1669361864012,1669361864069),
    (877914951986,877914952028)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100000011001 : RayRectangle := box_0010000001100.half false true

private def pw117 := cornerPower qLo qHi (59/64:ℚ) (8790356821163,8790356821174) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (1387059/33554432:ℚ) (64114871954,64114871960) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (31271475/33554432:ℚ) (8943298574013,8943298574023) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (33215949/33554432:ℚ) (9840588035810,9840588035814) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (1234381/33554432:ℚ) (53295094167,53295094172) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw117,pw63,![pw118,pw119,pw120,pw121]⟩

private def pw122 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw123 := cornerPower qLo qHi (1764423/33554432:ℚ) (93885751051,93885751057) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (31124551/33554432:ℚ) (8876792164523,8876792164533) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (33362873/33554432:ℚ) (9909667231990,9909667231994) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (857017/33554432:ℚ) (29890584421,29890584426) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw117,pw122,![pw123,pw124,pw125,pw126]⟩

private def pw127 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (1576975/33554432:ℚ) (78575750799,78575750805) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (30937103/33554432:ℚ) (8792208509641,8792208509652) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (33026033/33554432:ℚ) (9751559859128,9751559859133) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (1568753/33554432:ℚ) (77927419572,77927419577) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw127,pw63,![pw128,pw129,pw130,pw131]⟩

private def pw132 := cornerPower qLo qHi (1959729/33554432:ℚ) (110882592093,110882592099) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (30795569/33554432:ℚ) (8728541238901,8728541238912) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (33167567/33554432:ℚ) (9817879344984,9817879344988) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (1185999/33554432:ℚ) (50022398298,50022398303) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw127,pw122,![pw132,pw133,pw134,pw135]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (-59/64:ℚ) (-29/32:ℚ) pw17.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-59/64:ℚ):ℝ) ((-29/32:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap17Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (3/64:ℚ) pw79.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100000011001 : Fin 3 → ℚ := ![(5575861/16777216:ℚ), (1297/4096:ℚ), (-216615/131072:ℚ)]

private def mixed_00100000011001 : ℚ := (-2695/2048:ℚ)

private def form_00100000011001 : CornerBilinear := cornerBilinearOf 0 shift_00100000011001 mixed_00100000011001

private theorem check_00100000011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100000011001) (cross:=mixed_00100000011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100000011001) (ps:=profiles) box_00100000011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt24 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw35,pw67,pw64] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_0010000001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000001100 :=
  adaptiveCornerCheck_split box_0010000001100 false check_00100000011000 check_00100000011001

private def box_0010000001101 : RayRectangle := box_001000000110.half true true

private theorem check_0010000001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000001101 :=
  adaptiveCornerCheck_omitted (r:=box_0010000001101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(99907920551,99907920557),
    (1669361864012,1669361864069),
    (1975308641971,1975308642033)⟩,⟨(26083779124,26083779128),
    (1669361864012,1669361864069),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001000000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000110 :=
  adaptiveCornerCheck_split box_001000000110 true check_0010000001100 check_0010000001101

private def box_001000000111 : RayRectangle := box_00100000011.half false true

private def pw136 := cornerPower qLo qHi (1175425/16777216:ℚ) (147952126786,147952126793) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (15331201/16777216:ℚ) (8668793828099,8668793828111) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (16650367/16777216:ℚ) (9880429601581,9880429601585) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (397439/16777216:ℚ) (26529168072,26529168076) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw127,pw44,![pw136,pw137,pw138,pw139]⟩

private def pw140 := cornerPower qLo qHi (689097/8388608:ℚ) (190399840171,190399840179) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (7504841/8388608:ℚ) (8382423363711,8382423363724) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (8223799/8388608:ℚ) (9690400424390,9690400424395) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (359479/8388608:ℚ) (67880548770,67880548776) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw53,pw44,![pw140,pw141,pw142,pw143]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw62.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw62 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap19Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw79.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001000000111 : Fin 3 → ℚ := ![(-49129/4194304:ℚ), (-4165/65536:ℚ), (488857/131072:ℚ)]

private def mixed_001000000111 : ℚ := (76035/16384:ℚ)

private def form_001000000111 : CornerBilinear := cornerBilinearOf 0 shift_001000000111 mixed_001000000111

private theorem check_001000000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000000111) (cross:=mixed_001000000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000000111) (ps:=profiles) box_001000000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt27 pt22 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw65,pw35,pw67,pw65] (by decide +kernel) (gx:=gap18Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_00100000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000011 :=
  adaptiveCornerCheck_split box_00100000011 false check_001000000110 check_001000000111

private theorem check_0010000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000001 :=
  adaptiveCornerCheck_split box_0010000001 true check_00100000010 check_00100000011

private theorem check_001000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000 :=
  adaptiveCornerCheck_split box_001000000 false check_0010000000 check_0010000001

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

private def box_00100000110 : RayRectangle := box_0010000011.half false false

private theorem check_00100000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000110 :=
  adaptiveCornerCheck_omitted (r:=box_00100000110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100000111 : RayRectangle := box_0010000011.half false true

private def box_001000001110 : RayRectangle := box_00100000111.half true false

private def box_0010000011100 : RayRectangle := box_001000001110.half false false

private def box_00100000111000 : RayRectangle := box_0010000011100.half true false

private theorem check_00100000111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000111000 :=
  adaptiveCornerCheck_omitted (r:=box_00100000111000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8438786884725,8438786884738),
    (9440428223900,9440428223913),
    (9344872755736,9344872755750)⟩,⟨(148795504765,148795504772),
    (1975308641971,1975308642033),
    (2250731490695,2250731490759)⟩,⟨(41152263373,41152263377),
    (1669361864012,1669361864069),
    (877914951986,877914952028)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100000111001 : RayRectangle := box_0010000011100.half true true

private theorem check_00100000111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000111001 :=
  adaptiveCornerCheck_omitted (r:=box_00100000111001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8438786884725,8438786884738),
    (9440428223900,9440428223913),
    (9344872755736,9344872755750)⟩,⟨(204512365231,204512365239),
    (2250731490695,2250731490759),
    (2504042796019,2504042796085)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010000011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000011100 :=
  adaptiveCornerCheck_split box_0010000011100 true check_00100000111000 check_00100000111001

private def box_0010000011101 : RayRectangle := box_001000001110.half false true

private def pw144 := cornerPower qLo qHi (57/64:ℚ) (8322777298077,8322777298090) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (1276319/16777216:ℚ) (168580098881,168580098889) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (15169951/16777216:ℚ) (8524727928064,8524727928076) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (16549473/16777216:ℚ) (9785704448778,9785704448782) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (558689/16777216:ℚ) (45513372046,45513372050) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw144,pw44,![pw145,pw146,pw147,pw148]⟩

private def pw149 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (HlawkaLower.criticalCornerPowers.2.2.2.1.1)

private def pw150 := cornerPower qLo qHi (3360579/33554432:ℚ) (260669524212,260669524222) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (30099267/33554432:ℚ) (8417813971801,8417813971814) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (33339581/33554432:ℚ) (9898704148940,9898704148943) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (309437/33554432:ℚ) (5947298585,5947298588) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw144,pw149,![pw150,pw151,pw152,pw153]⟩

private def pw154 := cornerPower qLo qHi (1785083/16777216:ℚ) (286902306924,286902306934) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (14892283/16777216:ℚ) (8278745568278,8278745568291) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (16564997/16777216:ℚ) (9800257353035,9800257353039) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (312069/16777216:ℚ) (18083025873,18083025877) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw53,pw149,![pw154,pw155,pw156,pw157]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (-57/64:ℚ) (-7/8:ℚ) pw62.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-57/64:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw62 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap21Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (3/32:ℚ) pw64.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw64 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000011101 : Fin 3 → ℚ := ![(152879/524288:ℚ), (17517/65536:ℚ), (-308181/262144:ℚ)]

private def mixed_0010000011101 : ℚ := (-5837/8192:ℚ)

private def form_0010000011101 : CornerBilinear := cornerBilinearOf 0 shift_0010000011101 mixed_0010000011101

private theorem check_0010000011101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000011101) (cross:=mixed_0010000011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000011101) (ps:=profiles) box_0010000011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt30 pt28 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw17,pw67,pw64] (by decide +kernel) (gx:=gap20Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_001000001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000001110 :=
  adaptiveCornerCheck_split box_001000001110 false check_0010000011100 check_0010000011101

private def box_001000001111 : RayRectangle := box_00100000111.half true true

private theorem check_001000001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000001111 :=
  adaptiveCornerCheck_omitted (r:=box_001000001111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8322777298077,8322777298090),
    (9440428223900,9440428223913),
    (9248618931175,9248618931191)⟩,⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(0,0),
    (1316872427980,1316872428031),
    (1316872427980,1316872428031)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000111 :=
  adaptiveCornerCheck_split box_00100000111 true check_001000001110 check_001000001111

private theorem check_0010000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000011 :=
  adaptiveCornerCheck_split box_0010000011 false check_00100000110 check_00100000111

private theorem check_001000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000001 :=
  adaptiveCornerCheck_split box_001000001 false check_0010000010 check_0010000011

private theorem check_00100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000 :=
  adaptiveCornerCheck_split box_00100000 true check_001000000 check_001000001

private def box_00100001 : RayRectangle := box_0010000.half false true

private def box_001000010 : RayRectangle := box_00100001.half true false

private def pw158 := cornerPower qLo qHi (1145317/8388608:ℚ) (425972126277,425972126289) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (6912485/8388608:ℚ) (7358255608221,7358255608239) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (7767579/8388608:ℚ) (8852288550476,8852288550486) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (951835/8388608:ℚ) (317692671740,317692671751) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw22,pw44,![pw158,pw159,pw160,pw161]⟩

private def gap22Cap : ℚ := 4*(pw63.cert.values.hi)

private theorem gap22 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_uniform pw63 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw162 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def shift_001000010 : Fin 3 → ℚ := ![(4008475/16777216:ℚ), (57593/262144:ℚ), (-1713231/1048576:ℚ)]

private def mixed_001000010 : ℚ := (-23559/16384:ℚ)

private def form_001000010 : CornerBilinear := cornerBilinearOf 0 shift_001000010 mixed_001000010

private theorem check_001000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000010) (cross:=mixed_001000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000010) (ps:=profiles) box_001000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt28 pt17 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw162,pw35,pw67,pw46] (by decide +kernel) (gx:=gap10Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_001000011 : RayRectangle := box_00100001.half true true

private def pw163 := cornerPower qLo qHi (2200547/16777216:ℚ) (399726669207,399726669219) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (14783459/16777216:ℚ) (8183066533275,8183066533289) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (16673821/16777216:ℚ) (9902497795175,9902497795178) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (103395/16777216:ℚ) (3139667182,3139667185) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw53,pw31,![pw163,pw164,pw165,pw166]⟩

private def pw167 := cornerPower qLo qHi (6254245/33554432:ℚ) (697671497924,697671497940) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (27225765/33554432:ℚ) (7180145926406,7180145926425) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (31494491/33554432:ℚ) (9044598335484,9044598335493) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (2134363/33554432:ℚ) (126946730042,126946730049) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw22,pw31,![pw167,pw168,pw169,pw170]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw64.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw64 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001000011 : Fin 3 → ℚ := ![(3089271/16777216:ℚ), (300543/2097152:ℚ), (-794027/1048576:ℚ)]

private def mixed_001000011 : ℚ := (-28271/131072:ℚ)

private def form_001000011 : CornerBilinear := cornerBilinearOf 0 shift_001000011 mixed_001000011

private theorem check_001000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000011) (cross:=mixed_001000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000011) (ps:=profiles) box_001000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt33 pt32 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw17,pw67,pw45] (by decide +kernel) (gx:=gap10Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_00100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100001 :=
  adaptiveCornerCheck_split box_00100001 true check_001000010 check_001000011

private theorem check_0010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000 :=
  adaptiveCornerCheck_split box_0010000 false check_00100000 check_00100001

private def box_0010001 : RayRectangle := box_001000.half true true

private def box_00100010 : RayRectangle := box_0010001.half false false

private def box_001000100 : RayRectangle := box_00100010.half true false

private def box_0010001000 : RayRectangle := box_001000100.half false false

private theorem check_0010001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001000 :=
  adaptiveCornerCheck_omitted (r:=box_0010001000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(527515193131,527515193144),
    (2962962962958,2962962963027),
    (3756064194031,3756064194101)⟩,⟨(370370370368,370370370380),
    (1975308641971,1975308642033),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010001001 : RayRectangle := box_001000100.half false true

private theorem check_0010001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001001 :=
  adaptiveCornerCheck_omitted (r:=box_0010001001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(527515193131,527515193144),
    (2962962962958,2962962963027),
    (3756064194031,3756064194101)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000100 :=
  adaptiveCornerCheck_split box_001000100 false check_0010001000 check_0010001001

private def box_001000101 : RayRectangle := box_00100010.half true true

private theorem check_001000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000101 :=
  adaptiveCornerCheck_omitted (r:=box_001000101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(527515193131,527515193144),
    (1975308641971,1975308642033),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100010 :=
  adaptiveCornerCheck_split box_00100010 true check_001000100 check_001000101

private def box_00100011 : RayRectangle := box_0010001.half false true

private def box_001000110 : RayRectangle := box_00100011.half false false

private def box_0010001100 : RayRectangle := box_001000110.half true false

private def box_00100011000 : RayRectangle := box_0010001100.half false false

private def box_001000110000 : RayRectangle := box_00100011000.half true false

private theorem check_001000110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000110000 :=
  adaptiveCornerCheck_omitted (r:=box_001000110000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7864698390614,7864698390629),
    (9248618931175,9248618931191),
    (9053944576526,9053944576545)⟩,⟨(446386514298,446386514310),
    (2962962962958,2962962963027),
    (3376097236044,3376097236114)⟩,⟨(0,0),
    (1316872427980,1316872428031),
    (1316872427980,1316872428031)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001000110001 : RayRectangle := box_00100011000.half true true

private theorem check_001000110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000110001 :=
  adaptiveCornerCheck_omitted (r:=box_001000110001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7864698390614,7864698390629),
    (9248618931175,9248618931191),
    (9053944576526,9053944576545)⟩,⟨(613537095697,613537095711),
    (3376097236044,3376097236114),
    (3756064194031,3756064194101)⟩,⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100011000 :=
  adaptiveCornerCheck_split box_00100011000 true check_001000110000 check_001000110001

private def box_00100011001 : RayRectangle := box_0010001100.half false true

private def pw171 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (4832963/33554432:ℚ) (463656475133,463656475146) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (28950211/33554432:ℚ) (7914196386578,7914196386593) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (32915773/33554432:ℚ) (9700009679797,9700009679802) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (409917/33554432:ℚ) (9287123235,9287123238) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw171,pw31,![pw172,pw173,pw174,pw175]⟩

private def pw176 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw177 := cornerPower qLo qHi (6545563/33554432:ℚ) (749875294267,749875294283) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (28565659/33554432:ℚ) (7748224141936,7748224141952) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (33300325/33554432:ℚ) (9880237264615,9880237264619) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (1302683/33554432:ℚ) (58044188230,58044188235) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw171,pw176,![pw177,pw178,pw179,pw180]⟩

private def pw181 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw182 := cornerPower qLo qHi (1317319/8388608:ℚ) (531730806434,531730806447) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (7084487/8388608:ℚ) (7650557543494,7650557543511) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (8119865/8388608:ℚ) (9497010108187,9497010108193) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (255545/8388608:ℚ) (39522478804,39522478808) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw181,pw31,![pw182,pw183,pw184,pw185]⟩

private def pw186 := cornerPower qLo qHi (109279/524288:ℚ) (832890498285,832890498302) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (436959/524288:ℚ) (7491747640932,7491747640950) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (513313/524288:ℚ) (9670254686345,9670254686350) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (10975/524288:ℚ) (21806493000,21806493004) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw181,pw176,![pw186,pw187,pw188,pw189]⟩

private def pw190 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def gap24Cap : ℚ := cornerBlendUpper qHi (-27/32:ℚ) (-13/16:ℚ) pw190.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((-27/32:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw190 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap25Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw45.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw191 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_00100011001 : Fin 3 → ℚ := ![(2117961/8388608:ℚ), (111935/524288:ℚ), (-246871/262144:ℚ)]

private def mixed_00100011001 : ℚ := (-2995/8192:ℚ)

private def form_00100011001 : CornerBilinear := cornerBilinearOf 0 shift_00100011001 mixed_00100011001

private theorem check_00100011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100011001) (cross:=mixed_00100011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100011001) (ps:=profiles) box_00100011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt36 pt37 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw191,pw62,pw67,pw64] (by decide +kernel) (gx:=gap24Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_0010001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001100 :=
  adaptiveCornerCheck_split box_0010001100 false check_00100011000 check_00100011001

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

private def pw192 := cornerPower qLo qHi (8749517/33554432:ℚ) (1187826686806,1187826686826) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (27623885/33554432:ℚ) (7347268813304,7347268813322) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (33193523/33554432:ℚ) (9830059707524,9830059707529) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (2458061/33554432:ℚ) (158788245314,158788245321) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw181,pw13,![pw192,pw193,pw194,pw195]⟩

private def pw196 := cornerPower qLo qHi (4836439/16777216:ℚ) (1392555392646,1392555392667) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (13225047/16777216:ℚ) (6858631025779,6858631025799) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (16135081/16777216:ℚ) (9400195224657,9400195224664) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (642135/16777216:ℚ) (56749214830,56749214835) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw22,pw13,![pw196,pw197,pw198,pw199]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw32.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap27Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw45.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001000111 : Fin 3 → ℚ := ![(172835/2097152:ℚ), (1999/1048576:ℚ), (-582185/2097152:ℚ)]

private def mixed_001000111 : ℚ := (7701/16384:ℚ)

private def form_001000111 : CornerBilinear := cornerBilinearOf 0 shift_001000111 mixed_001000111

private theorem check_001000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000111) (cross:=mixed_001000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000111) (ps:=profiles) box_001000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt39 pt34 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw97,pw62,pw67,pw65] (by decide +kernel) (gx:=gap26Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_00100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100011 :=
  adaptiveCornerCheck_split box_00100011 false check_001000110 check_001000111

private theorem check_0010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_split box_0010001 false check_00100010 check_00100011

private theorem check_001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 true check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half false true

private def box_0010010 : RayRectangle := box_001001.half true false

private def pw200 := cornerPower qLo qHi (626251/2097152:ℚ) (1472592357691,1472592357713) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (1412683/2097152:ℚ) (5346184078546,5346184078571) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (1733045/2097152:ℚ) (7391512163639,7391512163657) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (422325/2097152:ℚ) (788665524289,788665524306) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw3,pw31,![pw200,pw201,pw202,pw203]⟩

private def gap28Cap : ℚ := 4*(pw44.cert.values.hi)

private theorem gap28 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_uniform pw44 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0010010 : Fin 3 → ℚ := ![(1576307/8388608:ℚ), (636201/4194304:ℚ), (-457451/524288:ℚ)]

private def mixed_0010010 : ℚ := (-51917/131072:ℚ)

private def form_0010010 : CornerBilinear := cornerBilinearOf 0 shift_0010010 mixed_0010010

private theorem check_0010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010010) (cross:=mixed_0010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010010) (ps:=profiles) box_0010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt34 pt18 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw97,pw15,pw48,pw97] (by decide +kernel) (gx:=gap12Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_0010011 : RayRectangle := box_001001.half true true

private def pw204 := cornerPower qLo qHi (13592425/33554432:ℚ) (2387683712347,2387683712373) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (21981033/33554432:ℚ) (5114928252948,5114928252974) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (28350615/33554432:ℚ) (7655978478756,7655978478772) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (3184791/33554432:ℚ) (239391131115,239391131124) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw204,pw205,pw206,pw207]⟩

private def shift_0010011 : Fin 3 → ℚ := ![(3105619/16777216:ℚ), (582309/4194304:ℚ), (-1782809/2097152:ℚ)]

private def mixed_0010011 : ℚ := (-9611/32768:ℚ)

private def form_0010011 : CornerBilinear := cornerBilinearOf 0 shift_0010011 mixed_0010011

private theorem check_0010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010011) (cross:=mixed_0010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010011) (ps:=profiles) box_0010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt40 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw190,pw48,pw191] (by decide +kernel) (gx:=gap12Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_split box_001001 true check_0010010 check_0010011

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

private def box_0010101010 : RayRectangle := box_001010101.half false false

private theorem check_0010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010101010 :=
  adaptiveCornerCheck_omitted (r:=box_0010101010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6977617654195,6977617654214),
    (8856253776909,8856253776931),
    (8655380965571,8655380965596)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(299723761657,299723761667),
    (1316872427980,1316872428031),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010101011 : RayRectangle := box_001010101.half false true

private theorem check_0010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010101011 :=
  adaptiveCornerCheck_omitted (r:=box_0010101011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6548922897766,6548922897788),
    (8655380965571,8655380965596),
    (8451144436577,8451144436606)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(175838397709,175838397717),
    (0,0),
    (3376097236044,3376097236114)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010101 :=
  adaptiveCornerCheck_split box_001010101 false check_0010101010 check_0010101011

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

private def box_00101100 : RayRectangle := box_0010110.half false false

private def box_001011000 : RayRectangle := box_00101100.half true false

private def pw208 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw209 := cornerPower qLo qHi (6638245/16777216:ℚ) (2300321341857,2300321341883) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (12929701/16777216:ℚ) (6617454305598,6617454305620) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (16430427/16777216:ℚ) (9674370880275,9674370880280) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (2443941/16777216:ℚ) (472034916623,472034916636) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw22,pw208,![pw209,pw210,pw211,pw212]⟩

private def pw213 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw214 := cornerPower qLo qHi (1325843/4194304:ℚ) (1611583401342,1611583401365) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (3160851/4194304:ℚ) (6386722347085,6386722347107) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (3917037/4194304:ℚ) (8972698566942,8972698566951) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (15123/4194304:ℚ) (1342461429,1342461432) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw213,pw13,![pw214,pw215,pw216,pw217]⟩

private def pw218 := cornerPower qLo qHi (14234701/33554432:ℚ) (2568961052807,2568961052834) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (24720461/33554432:ℚ) (6161494341029,6161494341052) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (31902643/33554432:ℚ) (9231079822561,9231079822569) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (3748941/33554432:ℚ) (310003969680,310003969690) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw213,pw208,![pw218,pw219,pw220,pw221]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-11/16:ℚ) pw98.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw98 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap30Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw33.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw222 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def shift_001011000 : Fin 3 → ℚ := ![(1844725/8388608:ℚ), (20425/131072:ℚ), (-224825/262144:ℚ)]

private def mixed_001011000 : ℚ := (-24345/131072:ℚ)

private def form_001011000 : CornerBilinear := cornerBilinearOf 0 shift_001011000 mixed_001011000

private theorem check_001011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001011000) (cross:=mixed_001011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001011000) (ps:=profiles) box_001011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt43 pt44 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw222,pw190,pw67,pw162] (by decide +kernel) (gx:=gap29Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_001011001 : RayRectangle := box_00101100.half true true

private theorem check_001011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001011001 :=
  adaptiveCornerCheck_omitted (r:=box_001011001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5924903518724,5924903518747),
    (8451144436577,8451144436606),
    (8031758343689,8031758343724)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(527515193131,527515193144),
    (1975308641971,1975308642033),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00101100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101100 :=
  adaptiveCornerCheck_split box_00101100 true check_001011000 check_001011001

private def box_00101101 : RayRectangle := box_0010110.half false true

private def pw223 := cornerPower qLo qHi (17914089/33554432:ℚ) (3698369386698,3698369386726) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (24205545/33554432:ℚ) (5959321313460,5959321313484) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (32417559/33554432:ℚ) (9468338467962,9468338467968) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (7428329/33554432:ℚ) (916375395937,916375395955) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw213,pw3,![pw223,pw224,pw225,pw226]⟩

private def pw227 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw228 := cornerPower qLo qHi (11550617/33554432:ℚ) (1844730827570,1844730827594) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (24133529/33554432:ℚ) (5931244249811,5931244249835) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (30392423/33554432:ℚ) (8548129127130,8548129127142) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (1032295/33554432:ℚ) (40144141929,40144141934) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw227,pw13,![pw228,pw229,pw230,pw231]⟩

private def pw232 := cornerPower qLo qHi (18898913/33554432:ℚ) (4025762403985,4025762404012) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (23093217/33554432:ℚ) (5531148754503,5531148754528) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (31432735/33554432:ℚ) (9016504979082,9016504979091) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (6316001/33554432:ℚ) (708621771969,708621771984) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw227,pw3,![pw232,pw233,pw234,pw235]⟩

private def pw236 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def gap31Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-5/8:ℚ) pw236.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw236 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap32Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw33.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw237 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw238 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def shift_00101101 : Fin 3 → ℚ := ![(3545675/16777216:ℚ), (72827/524288:ℚ), (-1781751/2097152:ℚ)]

private def mixed_00101101 : ℚ := (-40951/262144:ℚ)

private def form_00101101 : CornerBilinear := cornerBilinearOf 0 shift_00101101 mixed_00101101

private theorem check_00101101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00101101) (cross:=mixed_00101101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00101101) (ps:=profiles) box_00101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt46 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw237,pw238,pw48,pw33] (by decide +kernel) (gx:=gap31Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private theorem check_0010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010110 :=
  adaptiveCornerCheck_split box_0010110 false check_00101100 check_00101101

private def box_0010111 : RayRectangle := box_001011.half false true

private def pw239 := cornerPower qLo qHi (10445555/16777216:ℚ) (4718817064672,4718817064699) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (14720269/16777216:ℚ) (8127697905179,8127697905194) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (2056947/16777216:ℚ) (359179681942,359179681953) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw239,pw239,pw240,pw241]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010111 : Fin 3 → ℚ := ![(264725/2097152:ℚ), (5733/2097152:ℚ), (-2905937/4194304:ℚ)]

private def mixed_0010111 : ℚ := (49611/524288:ℚ)

private def form_0010111 : CornerBilinear := cornerBilinearOf 0 shift_0010111 mixed_0010111

private theorem check_0010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010111) (cross:=mixed_0010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010111) (ps:=profiles) box_0010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt48 pt42 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw236,pw32,pw35,pw191] (by decide +kernel) (gx:=gap33Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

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

private def pw242 := cornerPower qLo qHi (23976133/33554432:ℚ) (5870050412405,5870050412429) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (32364741/33554432:ℚ) (9443899247259,9443899247266) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (34744123/33554432:ℚ) (10567756558853,10567756558860) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw0,pw22,![pw242,pw243,pw244,pw242]⟩

private def pw245 := cornerPower qLo qHi (31528117/33554432:ℚ) (9059908662598,9059908662607) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (35580747/33554432:ℚ) (10973908622337,10973908622347) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw245,pw245,pw246,pw245]⟩

private def pw247 := cornerPower qLo qHi (12435701/16777216:ℚ) (6221229489855,6221229489878) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (15581429/16777216:ℚ) (8894114497023,8894114497033) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (16924427/16777216:ℚ) (10139428367821,10139428367825) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (11387125/16777216:ℚ) (5410552380381,5410552380406) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw71,pw22,![pw247,pw248,pw249,pw250]⟩

private def pw251 := cornerPower qLo qHi (32443227/33554432:ℚ) (9480223628160,9480223628166) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (30346075/33554432:ℚ) (8527477135214,8527477135226) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (34665637/33554432:ℚ) (10529944919414,10529944919420) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw71,pw0,![pw251,pw252,pw253,pw252]⟩

private def gap34Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw32.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00110010 : Fin 3 → ℚ := ![(2085099/16777216:ℚ), (106415/524288:ℚ), (-3589/4096:ℚ)]

private def mixed_00110010 : ℚ := (-19841/262144:ℚ)

private def form_00110010 : CornerBilinear := cornerBilinearOf 0 shift_00110010 mixed_00110010

private theorem check_00110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110010) (cross:=mixed_00110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110010) (ps:=profiles) box_00110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt51 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw48,pw48,pw66,pw48] (by decide +kernel) (gx:=gap6Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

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

private def pw254 := cornerPower qLo qHi (6805817/16777216:ℚ) (2393034072760,2393034072786) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (9971399/16777216:ℚ) (4383851642910,4383851642937) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (23583033/16777216:ℚ) (17154729666925,17154729666990) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw76,pw0,![pw254,pw255,pw254,pw256]⟩

private def pw257 := cornerPower qLo qHi (889845/2097152:ℚ) (2569767448858,2569767448885) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (1207307/2097152:ℚ) (4167798089380,4167798089408) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw76,pw76,![pw257,pw257,pw258,pw258]⟩

private def gap35Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap35 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw259 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.1)

private def shift_010 : Fin 3 → ℚ := ![(158731/1048576:ℚ), (164871/2097152:ℚ), (-5535969/8388608:ℚ)]

private def mixed_010 : ℚ := (-680243/8388608:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 0 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt18 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw236,pw17,pw190,pw259] (by decide +kernel) (gx:=gap13Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw260 := cornerPower qLo qHi (321515/1048576:ℚ) (1535615029105,1535615029127) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (583659/1048576:ℚ) (3951127003863,3951127003891) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (727061/1048576:ℚ) (5596865847049,5596865847074) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (464917/1048576:ℚ) (2755195589123,2755195589150) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw13,pw76,![pw260,pw261,pw262,pw263]⟩

private def pw264 := cornerPower qLo qHi (3094877/4194304:ℚ) (6176732314377,6176732314400) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (2046301/4194304:ℚ) (3206139561198,3206139561226) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (3196579/4194304:ℚ) (6501519968478,6501519968500) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (50851/4194304:ℚ) (9175729823,9175729826) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw264,pw265,pw266,pw267]⟩

private def gap36Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap36 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw268 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def pw269 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def shift_01100 : Fin 3 → ℚ := ![(677163/4194304:ℚ), (103555/1048576:ℚ), (-3084875/4194304:ℚ)]

private def mixed_01100 : ℚ := (-43911/1048576:ℚ)

private def form_01100 : CornerBilinear := cornerBilinearOf 0 shift_01100 mixed_01100

private theorem check_01100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100) (cross:=mixed_01100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100) (ps:=profiles) box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt49 pt56 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw268,pw17,pw269] (by decide +kernel) (gx:=gap2Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private def box_01101 : RayRectangle := box_0110.half true true

private def pw270 := cornerPower qLo qHi (35669655/33554432:ℚ) (11017402014996,11017402015007) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (18892439/33554432:ℚ) (4023576860341,4023576860369) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (31439209/33554432:ℚ) (9019448545929,9019448545938) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw270,pw271,pw272,pw271]⟩

private def pw273 := cornerPower qLo qHi (4971177/4194304:ℚ) (13090889527069,13090889527096) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (1825449/4194304:ℚ) (2675275917767,2675275917793) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (3417431/4194304:ℚ) (7227722970931,7227722970949) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw273,pw274,pw275,pw274]⟩

private def gap37Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101 : Fin 3 → ℚ := ![(3392549/16777216:ℚ), (558253/4194304:ℚ), (-6853647/8388608:ℚ)]

private def mixed_01101 : ℚ := (-231855/2097152:ℚ)

private def form_01101 : CornerBilinear := cornerBilinearOf 0 shift_01101 mixed_01101

private theorem check_01101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101) (cross:=mixed_01101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101) (ps:=profiles) box_01101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt58 pt57 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw236,pw35,pw237] (by decide +kernel) (gx:=gap2Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private theorem check_0110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw276 := cornerPower qLo qHi (44032341/33554432:ℚ) (15383680809859,15383680809906) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (10477909/33554432:ℚ) (1580667970403,1580667970426) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (23076523/33554432:ℚ) (5524812706493,5524812706518) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw76,pw0,![pw276,pw277,pw278,pw277]⟩

private def gap38Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap38 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap39Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap39 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw279 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.1)

private def shift_0111 : Fin 3 → ℚ := ![(158731/1048576:ℚ), (15329/262144:ℚ), (-13017605/16777216:ℚ)]

private def mixed_0111 : ℚ := (-313885/4194304:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 0 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt59 pt55 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw279,pw36,pw15,pw237] (by decide +kernel) (gx:=gap38Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private theorem check_011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw280 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw281 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt61 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw280,pw280,pw280,pw281]⟩

private def pw282 := cornerPower qLo qHi (64790967/33554432:ℚ) (28374363479451,28374363479653) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (2317897/33554432:ℚ) (144678549821,144678549828) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw282,pw283,pw283,pw283]⟩

private def gap40Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap40 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw284 := cornerPower (2-qHi) (2-qLo) (16/31:ℚ) (7599480737076,7599480737133) (by decide +kernel)

private def pw285 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(3133725/33554432:ℚ), (-841833/33554432:ℚ), (-24089543/33554432:ℚ)]

private def mixed_1 : ℚ := (-7120987/33554432:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 0 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt60 pt61 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw284,pw236,pw268,pw285] (by decide +kernel) (gx:=gap39Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 10 → Fin 4 → ℚ := ![![(247/1980:ℚ), (421/990:ℚ), (9/20:ℚ), (0:ℚ)], ![(247/2000:ℚ), (421/1000:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(1/10:ℚ), (9/20:ℚ), (9/20:ℚ), (0:ℚ)], ![(99/1000:ℚ), (891/2000:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (17/40:ℚ), (1783/3960:ℚ), (0:ℚ)], ![(247/2000:ℚ), (1683/4000:ℚ), (1783/4000:ℚ), (1/100:ℚ)], ![(367/3960:ℚ), (3593/7920:ℚ), (3593/7920:ℚ), (0:ℚ)], ![(367/4000:ℚ), (3593/8000:ℚ), (3593/8000:ℚ), (1/100:ℚ)], ![(367/3960:ℚ), (17/40:ℚ), (191/396:ℚ), (0:ℚ)], ![(367/4000:ℚ), (1683/4000:ℚ), (191/400:ℚ), (1/100:ℚ)]]

def coeffs : Fin 10 → Fin 3 → ℚ := ![![(9/20:ℚ), (421/990:ℚ), (247/1980:ℚ)], ![(3719587329/8388608000:ℚ), (1777070519/4194304000:ℚ), (1114879633/8388608000:ℚ)], ![(9/20:ℚ), (9/20:ℚ), (1/10:ℚ)], ![(1859797497/4194304000:ℚ), (3759655069/8388608000:ℚ), (909357937/8388608000:ℚ)], ![(1783/3960:ℚ), (17/40:ℚ), (247/1980:ℚ)], ![(465210407/1048576000:ℚ), (3552044981/8388608000:ℚ), (1114879763/8388608000:ℚ)], ![(3593/7920:ℚ), (3593/7920:ℚ), (367/3960:ℚ)], ![(1874924979/4194304000:ℚ), (3790215093/8388608000:ℚ), (848542949/8388608000:ℚ)], ![(191/396:ℚ), (17/40:ℚ), (367/3960:ℚ)], ![(398027719/838860800:ℚ), (3559694561/8388608000:ℚ), (848636249/8388608000:ℚ)]]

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


end HlawkaExplicitHighZeroBox1011Ray0
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(69/440:ℚ), (173/440:ℚ), (9/20:ℚ), (0:ℚ)], ![(621/4000:ℚ), (1557/4000:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(69/440:ℚ), (367/990:ℚ), (1871/3960:ℚ), (0:ℚ)], ![(621/4000:ℚ), (367/1000:ℚ), (1871/4000:ℚ), (1/100:ℚ)], ![(133/990:ℚ), (173/440:ℚ), (1871/3960:ℚ), (0:ℚ)], ![(133/1000:ℚ), (1557/4000:ℚ), (1871/4000:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(9/20:ℚ), (173/440:ℚ), (69/440:ℚ)], ![(2570128394551/5808000000000:ℚ), (50211045713647/127776000000000:ℚ), (21022129606231/127776000000000:ℚ)], ![(1871/3960:ℚ), (367/990:ℚ), (69/440:ℚ)], ![(531152530375451/1149984000000000:ℚ), (35760327525029/95832000000000:ℚ), (189707539324201/1149984000000000:ℚ)], ![(1871/3960:ℚ), (173/440:ℚ), (133/990:ℚ)], ![(532301084858579/1149984000000000:ℚ), (453556338774073/1149984000000000:ℚ), (13677214697279/95832000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(247/1980:ℚ), (421/990:ℚ), (9/20:ℚ), (0:ℚ)], ![(247/2000:ℚ), (421/1000:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(1/10:ℚ), (9/20:ℚ), (9/20:ℚ), (0:ℚ)], ![(99/1000:ℚ), (891/2000:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (17/40:ℚ), (1783/3960:ℚ), (0:ℚ)], ![(247/2000:ℚ), (1683/4000:ℚ), (1783/4000:ℚ), (1/100:ℚ)], ![(367/3960:ℚ), (3593/7920:ℚ), (3593/7920:ℚ), (0:ℚ)], ![(367/4000:ℚ), (3593/8000:ℚ), (3593/8000:ℚ), (1/100:ℚ)], ![(367/3960:ℚ), (17/40:ℚ), (191/396:ℚ), (0:ℚ)], ![(367/4000:ℚ), (1683/4000:ℚ), (191/400:ℚ), (1/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(9/20:ℚ), (421/990:ℚ), (247/1980:ℚ)], ![(3719587329/8388608000:ℚ), (1777070519/4194304000:ℚ), (1114879633/8388608000:ℚ)], ![(9/20:ℚ), (9/20:ℚ), (1/10:ℚ)], ![(1859797497/4194304000:ℚ), (3759655069/8388608000:ℚ), (909357937/8388608000:ℚ)], ![(1783/3960:ℚ), (17/40:ℚ), (247/1980:ℚ)], ![(465210407/1048576000:ℚ), (3552044981/8388608000:ℚ), (1114879763/8388608000:ℚ)], ![(3593/7920:ℚ), (3593/7920:ℚ), (367/3960:ℚ)], ![(1874924979/4194304000:ℚ), (3790215093/8388608000:ℚ), (848542949/8388608000:ℚ)], ![(191/396:ℚ), (17/40:ℚ), (367/3960:ℚ)], ![(398027719/838860800:ℚ), (3559694561/8388608000:ℚ), (848636249/8388608000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  refine ⟨?_,?_⟩
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox11000Ray1.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox1011Ray0.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj

#print axioms solution

