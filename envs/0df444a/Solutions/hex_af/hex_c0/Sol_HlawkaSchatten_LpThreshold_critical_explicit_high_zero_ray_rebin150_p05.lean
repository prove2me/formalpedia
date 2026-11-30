-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p05
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:37:26.185067+00:00
-- url     : https://prove2.me/submissions/d47d44bd-9d9b-45c3-a079-a6631b470be5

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

namespace HlawkaExplicitHighZeroBox11101Ray1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(223/1584:ℚ), (3241/7920:ℚ), (9/20:ℚ), (0:ℚ)],![(9/20:ℚ), (3241/7920:ℚ), (223/1584:ℚ)]⟩,
  ⟨![(223/1600:ℚ), (3241/8000:ℚ), (891/2000:ℚ), (1/100:ℚ)],![(92687343880297/209088000000000:ℚ), (3753241301741497/9199872000000000:ℚ), (91225837835029/613324800000000:ℚ)]⟩,
  ⟨![(247/1980:ℚ), (421/990:ℚ), (9/20:ℚ), (0:ℚ)],![(9/20:ℚ), (421/990:ℚ), (247/1980:ℚ)]⟩,
  ⟨![(247/2000:ℚ), (421/1000:ℚ), (891/2000:ℚ), (1/100:ℚ)],![(5804421346729/13068000000000:ℚ), (10131432360953/23958000000000:ℚ), (19110771020263/143748000000000:ℚ)]⟩,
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

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.1)

private def pw1 := cornerPower qLo qHi (29669385/33554432:ℚ) (8228060347938,8228060347952) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (37439479/33554432:ℚ) (11896312531587,11896312531604) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw4 := cornerPower qLo qHi (15330083/33554432:ℚ) (2889263968609,2889263968636) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (32107299/33554432:ℚ) (9325113341028,9325113341036) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (35001565/33554432:ℚ) (10692133266546,10692133266554) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (21699607/33554432:ℚ) (5011523045906,5011523045932) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (28632041/33554432:ℚ) (7776781776938,7776781776954) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (38476823/33554432:ℚ) (12422955605358,12422955605379) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw7,pw8,pw9]⟩

private def pw10 := cornerPower qLo qHi (955029/4194304:ℚ) (958151969155,958151969174) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (3052181/4194304:ℚ) (6042219928056,6042219928080) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (3239275/4194304:ℚ) (6639693813952,6639693813973) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw11]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw16 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def pw17 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.1)

private def pw18 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0000 : Fin 3 → ℚ := ![(244671/2097152:ℚ), (2948149/16777216:ℚ), (-673855/1048576:ℚ)]

private def mixed_0000 : ℚ := (279927/4194304:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 1 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half false false

private def box_000100 : RayRectangle := box_00010.half true false

private def box_0001000 : RayRectangle := box_000100.half false false

private def box_00010000 : RayRectangle := box_0001000.half true false

private def pw19 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw20 := cornerPower qLo qHi (5928739/16777216:ℚ) (1923008489674,1923008489699) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (16414499/16777216:ℚ) (9659510464921,9659510464927) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (17139933/16777216:ℚ) (10344823176592,10344823176598) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw19,![pw20,pw21,pw22,pw20]⟩

private def pw23 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw24 := cornerPower qLo qHi (6749059/16777216:ℚ) (2361480187462,2361480187488) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (15137667/16777216:ℚ) (8495991539272,8495991539284) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (16319613/16777216:ℚ) (9571159126418,9571159126424) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (8846211/16777216:ℚ) (3626099352372,3626099352400) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw23,pw3,![pw24,pw25,pw26,pw27]⟩

private def pw28 := cornerPower qLo qHi (627855/2097152:ℚ) (1478574855788,1478574855810) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (1938575/2097152:ℚ) (8828314744373,8828314744384) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (1993585/2097152:ℚ) (9228657095954,9228657095962) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (889999/2097152:ℚ) (2570472371002,2570472371029) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw23,pw19,![pw28,pw29,pw30,pw31]⟩

private def pw32 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw33 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw33.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw34 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw34.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw34 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw35 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def pw36 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def pw37 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def pw38 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_00010000 : Fin 3 → ℚ := ![(345855/2097152:ℚ), (4206503/16777216:ℚ), (-1214117/2097152:ℚ)]

private def mixed_00010000 : ℚ := (20167/262144:ℚ)

private def form_00010000 : CornerBilinear := cornerBilinearOf 1 shift_00010000 mixed_00010000

private theorem check_00010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010000) (cross:=mixed_00010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010000) (ps:=profiles) box_00010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw35,pw36,pw37,pw38] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_00010001 : RayRectangle := box_0001000.half true true

private def box_000100010 : RayRectangle := box_00010001.half false false

private def box_0001000100 : RayRectangle := box_000100010.half true false

private def pw39 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw40 := cornerPower qLo qHi (10147773/33554432:ℚ) (1502462104688,1502462104710) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (33216445/33554432:ℚ) (9840820939812,9840820939816) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (33892419/33554432:ℚ) (10160119756372,10160119756376) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw39,![pw40,pw41,pw42,pw40]⟩

private def pw43 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw44 := cornerPower qLo qHi (1368815/4194304:ℚ) (1695152308795,1695152308818) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (3990255/4194304:ℚ) (9239977089427,9239977089435) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (4136209/4194304:ℚ) (9781359062184,9781359062188) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (1630959/4194304:ℚ) (2237802002725,2237802002750) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw43,pw19,![pw44,pw45,pw46,pw47]⟩

private def pw48 := cornerPower qLo qHi (1155993/4194304:ℚ) (1296847886167,1296847886188) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (4039577/4194304:ℚ) (9421651810266,9421651810273) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (4086887/4194304:ℚ) (9597139157909,9597139157915) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (1418137/4194304:ℚ) (1792978324673,1792978324697) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw43,pw39,![pw48,pw49,pw50,pw51]⟩

private def pw52 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def pw53 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw53.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw53 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw54 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-5/16:ℚ) pw54.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw54 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw55 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.1)

private def pw56 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_0001000100 : Fin 3 → ℚ := ![(23049/131072:ℚ), (284345/1048576:ℚ), (-547065/1048576:ℚ)]

private def mixed_0001000100 : ℚ := (7129/65536:ℚ)

private def form_0001000100 : CornerBilinear := cornerBilinearOf 1 shift_0001000100 mixed_0001000100

private theorem check_0001000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001000100) (cross:=mixed_0001000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001000100) (ps:=profiles) box_0001000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt7 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw36,pw55,pw56] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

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

private def pw57 := cornerPower qLo qHi (7570291/33554432:ℚ) (944287193994,944287194012) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (32736115/33554432:ℚ) (9616229888126,9616229888131) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (32275597/33554432:ℚ) (9402704657975,9402704657982) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (9667443/33554432:ℚ) (1391315443351,1391315443372) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw43,pw13,![pw57,pw58,pw59,pw60]⟩

private def pw61 := cornerPower qLo qHi (6684763/33554432:ℚ) (775307578566,775307578583) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (31850587/33554432:ℚ) (9207217744281,9207217744290) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (31063973/33554432:ℚ) (8849424387930,8849424387940) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (10879067/33554432:ℚ) (1677654524288,1677654524311) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw23,pw13,![pw61,pw62,pw63,pw64]⟩

private def gap5Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw33.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw65 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap6Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw65.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw65 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw66 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw67 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def shift_000100011 : Fin 3 → ℚ := ![(25209/131072:ℚ), (4883489/16777216:ℚ), (-993397/2097152:ℚ)]

private def mixed_000100011 : ℚ := (1207/8192:ℚ)

private def form_000100011 : CornerBilinear := cornerBilinearOf 1 shift_000100011 mixed_000100011

private theorem check_000100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100011) (cross:=mixed_000100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100011) (ps:=profiles) box_000100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt10 pt6 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw66,pw36,pw36,pw67] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_00010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001 :=
  adaptiveCornerCheck_split box_00010001 false check_000100010 check_000100011

private theorem check_0001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000 :=
  adaptiveCornerCheck_split box_0001000 true check_00010000 check_00010001

private def box_0001001 : RayRectangle := box_000100.half false true

private def pw68 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw69 := cornerPower qLo qHi (11670671/33554432:ℚ) (1875212570932,1875212570956) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (28447887/33554432:ℚ) (7697653943561,7697653943578) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (30272369/33554432:ℚ) (8494672807781,8494672807793) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (20059279/33554432:ℚ) (4424503886579,4424503886606) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw68,pw3,![pw69,pw70,pw71,pw72]⟩

private def pw73 := cornerPower qLo qHi (2466239/16777216:ℚ) (478879141070,478879141083) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (15049151/16777216:ℚ) (8417386226117,8417386226130) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (14310977/16777216:ℚ) (7772439836484,7772439836500) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (6660543/16777216:ℚ) (2312580097829,2312580097854) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw68,pw13,![pw73,pw74,pw75,pw76]⟩

private def pw77 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw77.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw77 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw78 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.1)

private def gap8Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw65.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw65 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw79 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def shift_0001001 : Fin 3 → ℚ := ![(420029/2097152:ℚ), (4908763/16777216:ℚ), (-2092917/4194304:ℚ)]

private def mixed_0001001 : ℚ := (37581/262144:ℚ)

private def form_0001001 : CornerBilinear := cornerBilinearOf 1 shift_0001001 mixed_0001001

private theorem check_0001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001001) (cross:=mixed_0001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001001) (ps:=profiles) box_0001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt11 pt12 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw56,pw16,pw36,pw79] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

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

private def box_0001010010 : RayRectangle := box_000101001.half true false

private def pw80 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw81 := cornerPower qLo qHi (5924171/33554432:ℚ) (640220220939,640220220954) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (33187147/33554432:ℚ) (9827067127958,9827067127962) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (31824565/33554432:ℚ) (9195298002834,9195298002842) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (8021323/33554432:ℚ) (1034998320933,1034998320952) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw43,pw80,![pw81,pw82,pw83,pw84]⟩

private def pw85 := cornerPower qLo qHi (2527287/16777216:ℚ) (497802730951,497802730964) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (16158775/16777216:ℚ) (9422083399608,9422083399615) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (15298505/16777216:ℚ) (8639510188487,8639510188499) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (4624439/16777216:ℚ) (1297055483870,1297055483890) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw23,pw80,![pw85,pw86,pw87,pw88]⟩

private def pw89 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def gap9Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-3/16:ℚ) pw89.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw89 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001010010 : Fin 3 → ℚ := ![(56693/262144:ℚ), (5435967/16777216:ℚ), (-358579/1048576:ℚ)]

private def mixed_0001010010 : ℚ := (15931/65536:ℚ)

private def form_0001010010 : CornerBilinear := cornerBilinearOf 1 shift_0001010010 mixed_0001010010

private theorem check_0001010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001010010) (cross:=mixed_0001010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001010010) (ps:=profiles) box_0001010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt14 pt11 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw65,pw36,pw16,pw66] (by decide +kernel) (gx:=gap5Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_0001010011 : RayRectangle := box_000101001.half true true

private def box_00010100110 : RayRectangle := box_0001010011.half false false

private theorem check_00010100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100110 :=
  adaptiveCornerCheck_omitted (r:=box_00010100110) (main:=1) ![⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩,⟨(1003074095170,1003074095188),
    (4761456152524,4761456152591),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010100111 : RayRectangle := box_0001010011.half false true

private def pw90 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (5488349/33554432:ℚ) (567193224229,567193224242) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (32751325/33554432:ℚ) (9623312360924,9623312360930) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (31211811/33554432:ℚ) (8916269059973,8916269059983) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (8634077/33554432:ℚ) (1163083134101,1163083134121) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw90,pw80,![pw91,pw92,pw93,pw94]⟩

private def pw95 := cornerPower qLo qHi (3895557/33554432:ℚ) (329438421462,329438421473) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (33255685/33554432:ℚ) (9859253097491,9859253097495) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (30707451/33554432:ℚ) (8688988797097,8688988797108) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (7041285/33554432:ℚ) (841860529052,841860529069) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw90,pw78,![pw95,pw96,pw97,pw98]⟩

private def pw99 := cornerPower qLo qHi (1737297/16777216:ℚ) (274825037835,274825037844) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (16417361/16777216:ℚ) (9662180016110,9662180016115) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (15039919/16777216:ℚ) (8409203422928,8409203422940) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (3834449/16777216:ℚ) (963856107077,963856107095) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw23,pw78,![pw99,pw100,pw101,pw102]⟩

private def pw103 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.1)

private def gap10Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw33.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw104 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap11Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-1/8:ℚ) pw104.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw104 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw105 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_00010100111 : Fin 3 → ℚ := ![(128949/524288:ℚ), (3011179/8388608:ℚ), (-43167/262144:ℚ)]

private def mixed_00010100111 : ℚ := (3203/8192:ℚ)

private def form_00010100111 : CornerBilinear := cornerBilinearOf 1 shift_00010100111 mixed_00010100111

private theorem check_00010100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010100111) (cross:=mixed_00010100111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010100111) (ps:=profiles) box_00010100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt17 pt15 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw36,pw53,pw105] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_0001010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010011 :=
  adaptiveCornerCheck_split box_0001010011 false check_00010100110 check_00010100111

private theorem check_000101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101001 :=
  adaptiveCornerCheck_split box_000101001 true check_0001010010 check_0001010011

private theorem check_00010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100 :=
  adaptiveCornerCheck_split box_00010100 false check_000101000 check_000101001

private def box_00010101 : RayRectangle := box_0001010.half false true

private def pw106 := cornerPower qLo qHi (1840459/33554432:ℚ) (100378718045,100378718051) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (31200587/33554432:ℚ) (8911187639144,8911187639154) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (27519669/33554432:ℚ) (7303383941721,7303383941740) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (10229067/33554432:ℚ) (1521583762375,1521583762397) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw68,pw78,![pw106,pw107,pw108,pw109]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw104.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw104 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw110 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_00010101 : Fin 3 → ℚ := ![(581167/2097152:ℚ), (3214873/8388608:ℚ), (-285967/2097152:ℚ)]

private def mixed_00010101 : ℚ := (59075/131072:ℚ)

private def form_00010101 : CornerBilinear := cornerBilinearOf 1 shift_00010101 mixed_00010101

private theorem check_00010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010101) (cross:=mixed_00010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010101) (ps:=profiles) box_00010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt18 pt13 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw110,pw36,pw53,pw56] (by decide +kernel) (gx:=gap7Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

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

private def box_000101100110 : RayRectangle := box_00010110011.half true false

private theorem check_000101100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101100110 :=
  adaptiveCornerCheck_omitted (r:=box_000101100110) (main:=1) ![⟨(8322777298077,8322777298090),
    (9440428223900,9440428223913),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(299723761657,299723761667),
    (2962962962958,2962962963027),
    (2504042796019,2504042796085)⟩,⟨(899171284973,899171284991),
    (4444444444440,4444444444509),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000101100111 : RayRectangle := box_00010110011.half true true

private theorem check_000101100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101100111 :=
  adaptiveCornerCheck_omitted (r:=box_000101100111) (main:=1) ![⟨(8322777298077,8322777298090),
    (9440428223900,9440428223913),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(175838397709,175838397717),
    (2504042796019,2504042796085),
    (1975308641971,1975308642033)⟩,⟨(704262036380,704262036395),
    (4110497302741,4110497302810),
    (3376097236044,3376097236114)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00010110011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110011 :=
  adaptiveCornerCheck_split box_00010110011 true check_000101100110 check_000101100111

private theorem check_0001011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011001 :=
  adaptiveCornerCheck_split box_0001011001 false check_00010110010 check_00010110011

private theorem check_000101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101100 :=
  adaptiveCornerCheck_split box_000101100 false check_0001011000 check_0001011001

private def box_000101101 : RayRectangle := box_00010110.half true true

private def box_0001011010 : RayRectangle := box_000101101.half true false

private theorem check_0001011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011010 :=
  adaptiveCornerCheck_omitted (r:=box_0001011010) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1975308641971,1975308642033),
    (1316872427980,1316872428031)⟩,⟨(299723761657,299723761667),
    (3756064194031,3756064194101),
    (1316872427980,1316872428031)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001011011 : RayRectangle := box_000101101.half true true

private theorem check_0001011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011011 :=
  adaptiveCornerCheck_omitted (r:=box_0001011011) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (0,0)⟩,⟨(175838397709,175838397717),
    (3376097236044,3376097236114),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101101 :=
  adaptiveCornerCheck_split box_000101101 true check_0001011010 check_0001011011

private theorem check_00010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110 :=
  adaptiveCornerCheck_split box_00010110 true check_000101100 check_000101101

private def box_00010111 : RayRectangle := box_0001011.half false true

private def box_000101110 : RayRectangle := box_00010111.half true false

private def box_0001011100 : RayRectangle := box_000101110.half false false

private def pw111 := cornerPower qLo qHi (123245/2097152:ℚ) (111977845108,111977845114) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (2089325/2097152:ℚ) (9940910565143,9940910565147) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (1842835/2097152:ℚ) (8147319094913,8147319094927) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (385389/2097152:ℚ) (682173111598,682173111613) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw23,pw32,![pw111,pw112,pw113,pw114]⟩

private def pw115 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw116 := cornerPower qLo qHi (1322827/16777216:ℚ) (178419644639,178419644647) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (16002891/16777216:ℚ) (9278425248642,9278425248649) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (14405813/16777216:ℚ) (7854233653916,7854233653932) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (4468555/16777216:ℚ) (1228444035344,1228444035364) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw115,pw78,![pw116,pw117,pw118,pw119]⟩

private def pw120 := cornerPower qLo qHi (601359/16777216:ℚ) (51144656982,51144656987) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (16329999/16777216:ℚ) (9580815249993,9580815249999) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (14078705/16777216:ℚ) (7573449162473,7573449162490) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (3747087/16777216:ℚ) (929283046221,929283046239) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw115,pw32,![pw120,pw121,pw122,pw123]⟩

private def pw124 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def gap13Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw124.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw124 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw125 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.1)

private def gap14Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw125.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw125 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001011100 : Fin 3 → ℚ := ![(42389/131072:ℚ), (3656983/8388608:ℚ), (191117/524288:ℚ)]

private def mixed_0001011100 : ℚ := (29869/32768:ℚ)

private def form_0001011100 : CornerBilinear := cornerBilinearOf 1 shift_0001011100 mixed_0001011100

private theorem check_0001011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001011100) (cross:=mixed_0001011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001011100) (ps:=profiles) box_0001011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt20 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw104,pw36,pw15,pw105] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_0001011101 : RayRectangle := box_000101110.half false true

private def pw126 := cornerPower qLo qHi (124371/8388608:ℚ) (12622631630,12622631633) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (7988691/8388608:ℚ) (9254994526078,9254994526086) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (6691373/8388608:ℚ) (6988707179906,6988707179926) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (2221523/8388608:ℚ) (1217347832307,1217347832327) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw68,pw32,![pw126,pw127,pw128,pw129]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw77.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw77 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw130 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (HlawkaLower.criticalCornerPowers.2.1.2.1)

private def shift_0001011101 : Fin 3 → ℚ := ![(443303/1048576:ℚ), (8668449/16777216:ℚ), (905133/1048576:ℚ)]

private def mixed_0001011101 : ℚ := (99961/65536:ℚ)

private def form_0001011101 : CornerBilinear := cornerBilinearOf 1 shift_0001011101 mixed_0001011101

private theorem check_0001011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001011101) (cross:=mixed_0001011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001011101) (ps:=profiles) box_0001011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt22 pt19 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw130,pw36,pw33,pw54] (by decide +kernel) (gx:=gap15Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_000101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101110 :=
  adaptiveCornerCheck_split box_000101110 false check_0001011100 check_0001011101

private def box_000101111 : RayRectangle := box_00010111.half true true

private def box_0001011110 : RayRectangle := box_000101111.half false false

private def box_00010111100 : RayRectangle := box_0001011110.half true false

private def box_000101111000 : RayRectangle := box_00010111100.half false false

private theorem check_000101111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101111000 :=
  adaptiveCornerCheck_omitted (r:=box_000101111000) (main:=1) ![⟨(7864698390614,7864698390629),
    (9248618931175,9248618931191),
    (9053944576526,9053944576545)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1975308641971,1975308642033),
    (1316872427980,1316872428031)⟩,⟨(704262036380,704262036395),
    (4110497302741,4110497302810),
    (3376097236044,3376097236114)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000101111001 : RayRectangle := box_00010111100.half false true

private def pw131 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (1581759/33554432:ℚ) (78953896272,78953896278) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (33039039/33554432:ℚ) (9757647239492,9757647239497) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (28826945/33554432:ℚ) (7860853577606,7860853577622) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (6824639/33554432:ℚ) (801177340042,801177340058) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw131,pw32,![pw132,pw133,pw134,pw135]⟩

private def pw136 := cornerPower qLo qHi (451179/16777216:ℚ) (32435516895,32435516899) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (16704107/16777216:ℚ) (9931021184640,9931021184644) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (14228885/16777216:ℚ) (7701892912947,7701892912963) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (3072619/16777216:ℚ) (678496978446,678496978462) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw131,pw52,![pw136,pw137,pw138,pw139]⟩

private def pw140 := cornerPower qLo qHi (557855/33554432:ℚ) (15135244795,15135244799) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (33063711/33554432:ℚ) (9769198673179,9769198673183) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (27753697/33554432:ℚ) (7402067622737,7402067622755) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (6849311/33554432:ℚ) (805772821895,805772821911) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw115,pw52,![pw140,pw141,pw142,pw143]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (-27/32:ℚ) (-13/16:ℚ) pw124.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-27/32:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw124 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw144 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.1)

private def gap17Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw144.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw144 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000101111001 : Fin 3 → ℚ := ![(214323/524288:ℚ), (4315559/8388608:ℚ), (777413/524288:ℚ)]

private def mixed_000101111001 : ℚ := (17269/8192:ℚ)

private def form_000101111001 : CornerBilinear := cornerBilinearOf 1 shift_000101111001 mixed_000101111001

private theorem check_000101111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101111001) (cross:=mixed_000101111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101111001) (ps:=profiles) box_000101111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt25 pt22 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw36,pw33,pw65] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_00010111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111100 :=
  adaptiveCornerCheck_split box_00010111100 false check_000101111000 check_000101111001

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

private def pw145 := cornerPower qLo qHi (4007/8388608:ℚ) (54518599,54518602) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (8130471/8388608:ℚ) (9516678758493,9516678758499) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (6549593/8388608:ℚ) (6755464634986,6755464635007) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (2101159/8388608:ℚ) (1114477842628,1114477842647) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw68,pw52,![pw145,pw146,pw147,pw148]⟩

private def pw149 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_00010111110 : Fin 3 → ℚ := ![(167539/262144:ℚ), (2942687/4194304:ℚ), (500929/131072:ℚ)]

private def mixed_00010111110 : ℚ := (163407/32768:ℚ)

private def form_00010111110 : CornerBilinear := cornerBilinearOf 1 shift_00010111110 mixed_00010111110

private theorem check_00010111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010111110) (cross:=mixed_00010111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010111110) (ps:=profiles) box_00010111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt26 pt23 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw36,pw149,pw105] (by decide +kernel) (gx:=gap15Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_00010111111 : RayRectangle := box_0001011111.half true true

private def box_000101111110 : RayRectangle := box_00010111111.half true false

private def pw150 := cornerPower qLo qHi (137369/16777216:ℚ) (4925506167,4925506171) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (16652441/16777216:ℚ) (9882380324484,9882380324488) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (13756263/16777216:ℚ) (7300379611992,7300379612010) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (3283097/16777216:ℚ) (753624862962,753624862978) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw115,pw103,![pw150,pw151,pw152,pw153]⟩

private def pw154 := cornerPower qLo qHi (15841/4194304:ℚ) (1444875138,1444875141) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (4112927/4194304:ℚ) (9694238661435,9694238661440) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (3227105/4194304:ℚ) (6600199728188,6600199728209) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (1032735/4194304:ℚ) (1084624163985,1084624164004) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw68,pw103,![pw154,pw155,pw156,pw157]⟩

private def pw158 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.1)

private def pw159 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.1)

private def gap18Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw159.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw159 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000101111110 : Fin 3 → ℚ := ![(787471/1048576:ℚ), (1671809/2097152:ℚ), (225465/32768:ℚ)]

private def mixed_000101111110 : ℚ := (140361/16384:ℚ)

private def form_000101111110 : CornerBilinear := cornerBilinearOf 1 shift_000101111110 mixed_000101111110

private theorem check_000101111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101111110) (cross:=mixed_000101111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101111110) (ps:=profiles) box_000101111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt28 pt27 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw144,pw36,pw149,pw105] (by decide +kernel) (gx:=gap15Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_000101111111 : RayRectangle := box_00010111111.half true true

private def box_0001011111110 : RayRectangle := box_000101111111.half false false

private def box_00010111111100 : RayRectangle := box_0001011111110.half true false

private def pw160 := cornerPower qLo qHi (151133/33554432:ℚ) (1910112317,1910112320) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (33443421/33554432:ℚ) (9947614091803,9947614091806) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (27373987/33554432:ℚ) (7242200715930,7242200715949) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (6442589/33554432:ℚ) (731263797674,731263797689) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw115,pw158,![pw160,pw161,pw162,pw163]⟩

private def pw164 := cornerPower qLo qHi (25/32:ℚ) (6762016379352,6762016379372) (HlawkaLower.criticalCornerPowers.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw165 := cornerPower qLo qHi (15615/16777216:ℚ) (156926641,156926644) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (16530687/16777216:ℚ) (9768104273212,9768104273217) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (13353729/16777216:ℚ) (6964705174793,6964705174813) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (3685631/16777216:ℚ) (905242494895,905242494912) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw164,pw103,![pw165,pw166,pw167,pw168]⟩

private def pw169 := cornerPower qLo qHi (15093/33554432:ℚ) (49564554,49564557) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (33277195/33554432:ℚ) (9869362364417,9869362364421) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (26491637/33554432:ℚ) (6875712544551,6875712544571) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (7324939/33554432:ℚ) (896242566042,896242566060) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw164,pw158,![pw169,pw170,pw171,pw172]⟩

private def pw173 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def gap19Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-25/32:ℚ) pw173.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-25/32:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw173 (B:=(25/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw174 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw175 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.1)

private def gap20Cap : ℚ := cornerBlendUpper qHi (-1/64:ℚ) (-1/128:ℚ) pw175.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw175 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010111111100 : Fin 3 → ℚ := ![(27209/32768:ℚ), (1811525/2097152:ℚ), (2016799/131072:ℚ)]

private def mixed_00010111111100 : ℚ := (38641/2048:ℚ)

private def form_00010111111100 : CornerBilinear := cornerBilinearOf 1 shift_00010111111100 mixed_00010111111100

private theorem check_00010111111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010111111100) (cross:=mixed_00010111111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010111111100) (ps:=profiles) box_00010111111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt30 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw144,pw36,pw149,pw65] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_00010111111101 : RayRectangle := box_0001011111110.half true true

private theorem check_00010111111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111111101 :=
  adaptiveCornerCheck_omitted (r:=box_00010111111101) (main:=1) ![⟨(6977617654195,6977617654214),
    (8856253776909,8856253776931),
    (8655380965571,8655380965596)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1524157901,1524157904),
    (585276634656,585276634690),
    (0,0)⟩,⟨(824029114590,824029114607),
    (4195745877285,4195745877355),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001011111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011111110 :=
  adaptiveCornerCheck_split box_0001011111110 true check_00010111111100 check_00010111111101

private def box_0001011111111 : RayRectangle := box_000101111111.half false true

private def pw176 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw177 := cornerPower qLo qHi (101925/33554432:ℚ) (1023070980,1023070983) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (33452507/33554432:ℚ) (9951897943862,9951897943865) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (26316325/33554432:ℚ) (6803734942710,6803734942731) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (7238107/33554432:ℚ) (879461889096,879461889113) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw164,pw176,![pw177,pw178,pw179,pw180]⟩

private def pw181 := cornerPower qLo qHi (191761/16777216:ℚ) (8357316313,8357316317) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (16585455/16777216:ℚ) (9819447800645,9819447800649) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (12774673/16777216:ℚ) (6492139216331,6492139216352) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (4002543/16777216:ℚ) (1031679673236,1031679673255) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw68,pw176,![pw181,pw182,pw183,pw184]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (-25/32:ℚ) (-3/4:ℚ) pw77.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((-25/32:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw77 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap22Cap : ℚ := 4*(pw158.cert.values.hi)

private theorem gap22 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_uniform pw158 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0001011111111 : Fin 3 → ℚ := ![(242691/524288:ℚ), (4817683/8388608:ℚ), (-1480993/131072:ℚ)]

private def mixed_0001011111111 : ℚ := (-123639/8192:ℚ)

private def form_0001011111111 : CornerBilinear := cornerBilinearOf 1 shift_0001011111111 mixed_0001011111111

private theorem check_0001011111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001011111111) (cross:=mixed_0001011111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001011111111) (ps:=profiles) box_0001011111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt33 pt29 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw144,pw36,pw124,pw65] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_000101111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101111111 :=
  adaptiveCornerCheck_split box_000101111111 false check_0001011111110 check_0001011111111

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

private def pw185 := cornerPower qLo qHi (1299297/33554432:ℚ) (57805244558,57805244563) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (26465121/33554432:ℚ) (6864807969598,6864807969618) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (23866527/33554432:ℚ) (5827575296322,5827575296346) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (18076513/33554432:ℚ) (3751657885576,3751657885604) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw185,pw186,pw187,pw188]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000110 : Fin 3 → ℚ := ![(958381/4194304:ℚ), (1315933/4194304:ℚ), (-1352115/4194304:ℚ)]

private def mixed_000110 : ℚ := (198629/524288:ℚ)

private def form_000110 : CornerBilinear := cornerBilinearOf 1 shift_000110 mixed_000110

private theorem check_000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000110) (cross:=mixed_000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000110) (ps:=profiles) box_000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt13 pt3 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw15,pw15,pw77] (by decide +kernel) (gx:=gap23Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_000111 : RayRectangle := box_00011.half true true

private def box_0001110 : RayRectangle := box_000111.half true false

private def pw189 := cornerPower qLo qHi (455787/16777216:ℚ) (32962136435,32962136439) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (14224277/16777216:ℚ) (7697940002928,7697940002944) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (10941547/16777216:ℚ) (5078853827700,5078853827726) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (7932821/16777216:ℚ) (3050872062285,3050872062312) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw3,pw78,![pw189,pw190,pw191,pw192]⟩

private def pw193 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def pw194 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def shift_0001110 : Fin 3 → ℚ := ![(2323419/4194304:ℚ), (9913001/16777216:ℚ), (1648577/2097152:ℚ)]

private def mixed_0001110 : ℚ := (220287/131072:ℚ)

private def form_0001110 : CornerBilinear := cornerBilinearOf 1 shift_0001110 mixed_0001110

private theorem check_0001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001110) (cross:=mixed_0001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001110) (ps:=profiles) box_0001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt19 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw193,pw53,pw33,pw194] (by decide +kernel) (gx:=gap23Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_0001111 : RayRectangle := box_000111.half true true

private def box_00011110 : RayRectangle := box_0001111.half false false

private def pw195 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw196 := cornerPower qLo qHi (94707/8388608:ℚ) (8195776888,8195776891) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (7434739/8388608:ℚ) (8258661220907,8258661220921) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (6196749/8388608:ℚ) (6187799459460,6187799459483) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (3240435/8388608:ℚ) (2214487594696,2214487594722) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw195,pw78,![pw196,pw197,pw198,pw199]⟩

private def pw200 := cornerPower qLo qHi (1891937/33554432:ℚ) (104864943092,104864943098) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (31662495/33554432:ℚ) (9121187947362,9121187947371) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (22863457/33554432:ℚ) (5444181263587,5444181263612) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (10690975/33554432:ℚ) (1631914839430,1631914839453) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw195,pw176,![pw200,pw201,pw202,pw203]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw79.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap25Cap : ℚ := 4*(pw32.cert.values.hi)

private theorem gap25 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_uniform pw32 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00011110 : Fin 3 → ℚ := ![(588737/2097152:ℚ), (1835801/4194304:ℚ), (-407533/2097152:ℚ)]

private def mixed_00011110 : ℚ := (-731/4096:ℚ)

private def form_00011110 : CornerBilinear := cornerBilinearOf 1 shift_00011110 mixed_00011110

private theorem check_00011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011110) (cross:=mixed_00011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011110) (ps:=profiles) box_00011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt34 pt37 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw36,pw149,pw56] (by decide +kernel) (gx:=gap24Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_00011111 : RayRectangle := box_0001111.half false true

private def pw204 := cornerPower qLo qHi (3644577/33554432:ℚ) (296437591614,296437591624) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (29909855/33554432:ℚ) (8334009130859,8334009130872) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (20421793/33554432:ℚ) (4551906076991,4551906077018) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (13132639/33554432:ℚ) (2260943079008,2260943079033) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw3,pw176,![pw204,pw205,pw206,pw207]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00011111 : Fin 3 → ℚ := ![(5383/32768:ℚ), (6122079/16777216:ℚ), (-2484803/2097152:ℚ)]

private def mixed_00011111 : ℚ := (-231119/131072:ℚ)

private def form_00011111 : CornerBilinear := cornerBilinearOf 1 shift_00011111 mixed_00011111

private theorem check_00011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011111) (cross:=mixed_00011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011111) (ps:=profiles) box_00011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt38 pt36 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw104,pw16,pw77,pw14] (by decide +kernel) (gx:=gap26Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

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

private def box_001000010010100 : RayRectangle := box_00100001001010.half false false

private theorem check_001000010010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000010010100 :=
  adaptiveCornerCheck_omitted (r:=box_001000010010100) (main:=1) ![⟨(6655154858678,6655154858699),
    (8655380965571,8655380965596),
    (8553695213410,8553695213437)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1524157901,1524157904),
    (0,0),
    (585276634656,585276634690)⟩,⟨(924753033118,924753033136),
    (4279782806063,4279782806133),
    (4023975367341,4023975367411)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001000010010101 : RayRectangle := box_00100001001010.half false true

private def pw208 := cornerPower qLo qHi (49/64:ℚ) (6548922897766,6548922897788) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (1819/262144:ℚ) (3789047080,3789047083) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (260325/262144:ℚ) (9890243912087,9890243912090) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (202523/262144:ℚ) (6643245072098,6643245072119) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (59621/262144:ℚ) (956414522140,956414522158) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw208,pw176,![pw209,pw210,pw211,pw212]⟩

private def pw213 := cornerPower qLo qHi (22929/2097152:ℚ) (7789337933,7789337936) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (2090607/2097152:ℚ) (9950580089452,9950580089456) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (1612177/2097152:ℚ) (6591284237424,6591284237446) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (468591/2097152:ℚ) (929928161654,929928161671) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw208,pw158,![pw213,pw214,pw215,pw216]⟩

private def pw217 := cornerPower qLo qHi (529357/33554432:ℚ) (13928220137,13928220140) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (33287219/33554432:ℚ) (9874074748628,9874074748632) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (25433037/33554432:ℚ) (6445359094462,6445359094484) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (7859251/33554432:ℚ) (1002049549712,1002049549731) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw68,pw158,![pw217,pw218,pw219,pw220]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (-49/64:ℚ) (-3/4:ℚ) pw77.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((-49/64:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw77 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap28Cap : ℚ := 4*(pw174.cert.values.hi)

private theorem gap28 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_uniform pw174 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_001000010010101 : Fin 3 → ℚ := ![(55727/131072:ℚ), (4580287/8388608:ℚ), (-581307/131072:ℚ)]

private def mixed_001000010010101 : ℚ := (-11803/2048:ℚ)

private def form_001000010010101 : CornerBilinear := cornerBilinearOf 1 shift_001000010010101 mixed_001000010010101

private theorem check_001000010010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000010010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000010010101) (cross:=mixed_001000010010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000010010101) (ps:=profiles) box_001000010010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt41 pt34 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw144,pw36,pw173,pw65] (by decide +kernel) (gx:=gap27Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private theorem check_00100001001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001001010 :=
  adaptiveCornerCheck_split box_00100001001010 false check_001000010010100 check_001000010010101

private def box_00100001001011 : RayRectangle := box_0010000100101.half true true

private def box_001000010010110 : RayRectangle := box_00100001001011.half false false

private theorem check_001000010010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000010010110 :=
  adaptiveCornerCheck_omitted (r:=box_001000010010110) (main:=1) ![⟨(6655154858678,6655154858699),
    (8655380965571,8655380965596),
    (8553695213410,8553695213437)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8694593040,8694593044),
    (585276634656,585276634690),
    (877914951986,877914952028)⟩,⟨(873855376733,873855376750),
    (4195745877285,4195745877355),
    (3936112789734,3936112789804)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001000010010111 : RayRectangle := box_00100001001011.half false true

private def box_0010000100101110 : RayRectangle := box_001000010010111.half false false

private theorem check_0010000100101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000100101110 :=
  adaptiveCornerCheck_omitted (r:=box_0010000100101110) (main:=1) ![⟨(6496043831467,6496043831489),
    (8553695213410,8553695213437),
    (8502529524126,8502529524154)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8694593040,8694593044),
    (585276634656,585276634690),
    (877914951986,877914952028)⟩,⟨(950598675321,950598675339),
    (4279782806063,4279782806133),
    (4110497302741,4110497302810)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010000100101111 : RayRectangle := box_001000010010111.half false true

private def pw221 := cornerPower qLo qHi (97/128:ℚ) (6443323155001,6443323155023) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (55833/4194304:ℚ) (10640856068,10640856071) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (4171239/4194304:ℚ) (9912981231071,9912981231075) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (3201561/4194304:ℚ) (6517587533137,6517587533159) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (959975/4194304:ℚ) (966028732776,966028732794) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw221,pw158,![pw222,pw223,pw224,pw225]⟩

private def pw226 := cornerPower qLo qHi (595981/33554432:ℚ) (16807202861,16807202865) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (33482739/33554432:ℚ) (9966156576461,9966156576464) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (25499661/33554432:ℚ) (6472140359666,6472140359688) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (7530483/33554432:ℚ) (936429195697,936429195715) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw221,pw103,![pw226,pw227,pw228,pw229]⟩

private def pw230 := cornerPower qLo qHi (341417/16777216:ℚ) (20851597947,20851597951) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (16697943/16777216:ℚ) (9925213468402,9925213468406) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (12662185/16777216:ℚ) (6401765550576,6401765550598) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (3852887/16777216:ℚ) (971212281146,971212281164) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw68,pw103,![pw230,pw231,pw232,pw233]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (-97/128:ℚ) (-3/4:ℚ) pw77.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((-97/128:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw77 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap30Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (1/64:ℚ) pw175.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw175 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000100101111 : Fin 3 → ℚ := ![(52539/131072:ℚ), (1107771/2097152:ℚ), (-421765/131072:ℚ)]

private def mixed_0010000100101111 : ℚ := (-65/16:ℚ)

private def form_0010000100101111 : CornerBilinear := cornerBilinearOf 1 shift_0010000100101111 mixed_0010000100101111

private theorem check_0010000100101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000100101111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000100101111) (cross:=mixed_0010000100101111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000100101111) (ps:=profiles) box_0010000100101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt44 pt42 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw144,pw36,pw173,pw65] (by decide +kernel) (gx:=gap29Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_001000010010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000010010111 :=
  adaptiveCornerCheck_split box_001000010010111 false check_0010000100101110 check_0010000100101111

private theorem check_00100001001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001001011 :=
  adaptiveCornerCheck_split box_00100001001011 false check_001000010010110 check_001000010010111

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

private def pw234 := cornerPower qLo qHi (333897/8388608:ℚ) (60385108284,60385108289) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (9103287/8388608:ℚ) (11383593499220,11383593499233) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (7673929/8388608:ℚ) (8683726455848,8683726455860) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw0,pw78,![pw234,pw235,pw236,pw234]⟩

private def pw237 := cornerPower qLo qHi (2156609/16777216:ℚ) (387150714334,387150714345) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (18814911/16777216:ℚ) (11992315204509,11992315204527) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (14739521/16777216:ℚ) (8144552282694,8144552282709) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw237,pw238,pw239,pw237]⟩

private def pw240 := cornerPower qLo qHi (720765/8388608:ℚ) (204453465385,204453465393) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (8716419/8388608:ℚ) (10626414939641,10626414939648) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (7012221/8388608:ℚ) (7527236213801,7527236213818) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (327811/8388608:ℚ) (58649942801,58649942806) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw23,pw78,![pw240,pw241,pw242,pw243]⟩

private def pw244 := cornerPower qLo qHi (3027191/16777216:ℚ) (662666433794,662666433809) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (17944329/16777216:ℚ) (11124807849679,11124807849690) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (13512951/16777216:ℚ) (7096783537977,7096783537996) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (930039/16777216:ℚ) (102079941304,102079941310) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw23,pw13,![pw244,pw245,pw246,pw247]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw104.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw104 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100010 : Fin 3 → ℚ := ![(185843/524288:ℚ), (3794509/8388608:ℚ), (-1215007/1048576:ℚ)]

private def mixed_00100010 : ℚ := (-48423/65536:ℚ)

private def form_00100010 : CornerBilinear := cornerBilinearOf 1 shift_00100010 mixed_00100010

private theorem check_00100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100010) (cross:=mixed_00100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100010) (ps:=profiles) box_00100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt47 pt48 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw17,pw53,pw193] (by decide +kernel) (gx:=gap1Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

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

private def box_001001 : RayRectangle := box_00100.half false true

private def box_0010010 : RayRectangle := box_001001.half true false

private def box_00100100 : RayRectangle := box_0010010.half false false

private def box_001001000 : RayRectangle := box_00100100.half true false

private def box_0010010000 : RayRectangle := box_001001000.half false false

private def box_00100100000 : RayRectangle := box_0010010000.half true false

private def box_001001000000 : RayRectangle := box_00100100000.half true false

private def pw248 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw249 := cornerPower qLo qHi (1091129/33554432:ℚ) (43830440186,43830440191) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (32463303/33554432:ℚ) (9489523335975,9489523335981) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (24159801/33554432:ℚ) (5941481311934,5941481311958) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (9394631/33554432:ℚ) (1329601574730,1329601574751) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw248,pw176,![pw249,pw250,pw251,pw252]⟩

private def pw253 := cornerPower qLo qHi (718789/16777216:ℚ) (67855260585,67855260591) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (16320571/16777216:ℚ) (9572049652488,9572049652494) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (11990981/16777216:ℚ) (5872312485416,5872312485440) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (4524091/16777216:ℚ) (1252729978020,1252729978040) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw248,pw103,![pw253,pw254,pw255,pw256]⟩

private def pw257 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def gap32Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-11/16:ℚ) pw257.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw257 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap33Cap : ℚ := 4*(pw158.cert.values.hi)

private theorem gap33 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_uniform pw158 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_001001000000 : Fin 3 → ℚ := ![(340969/1048576:ℚ), (3951205/8388608:ℚ), (-150703/65536:ℚ)]

private def mixed_001001000000 : ℚ := (-47137/16384:ℚ)

private def form_001001000000 : CornerBilinear := cornerBilinearOf 1 shift_001001000000 mixed_001001000000

private theorem check_001001000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001000000) (cross:=mixed_001001000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001000000) (ps:=profiles) box_001001000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt45 pt50 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw36,pw173,pw105] (by decide +kernel) (gx:=gap32Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_001001000001 : RayRectangle := box_00100100000.half true true

private def box_0010010000010 : RayRectangle := box_001001000001.half false false

private def box_00100100000100 : RayRectangle := box_0010010000010.half false false

private def box_001001000001000 : RayRectangle := box_00100100000100.half true false

private def pw258 := cornerPower qLo qHi (3/128:ℚ) (26083779124,26083779128) (HlawkaLower.criticalCornerPowers.2.2.2.2.2.1.2.1)

private def pw259 := cornerPower qLo qHi (210595/8388608:ℚ) (29085510076,29085510080) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (8374621/8388608:ℚ) (9973585537977,9973585537980) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (6305443/8388608:ℚ) (6360706983190,6360706983212) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (1886557/8388608:ℚ) (939534321469,939534321487) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw68,pw258,![pw259,pw260,pw261,pw262]⟩

private def pw263 := cornerPower qLo qHi (47/64:ℚ) (6130344405266,6130344405289) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (215611/8388608:ℚ) (30191141320,30191141325) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (8304069/8388608:ℚ) (9840741583179,9840741583183) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (6244923/8388608:ℚ) (6264216344978,6264216345001) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (2012613/8388608:ℚ) (1040961790520,1040961790538) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw263,pw103,![pw264,pw265,pw266,pw267]⟩

private def pw268 := cornerPower qLo qHi (128471/4194304:ℚ) (39865472004,39865472008) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (4164137/4194304:ℚ) (9886243626672,9886243626676) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (3110359/4194304:ℚ) (6225777452994,6225777453017) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (985641/4194304:ℚ) (1007283851928,1007283851947) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw263,pw258,![pw268,pw269,pw270,pw271]⟩

private def pw272 := cornerPower (2-qHi) (2-qLo) (64/47:ℚ) (11367084963319,11367084963360) (by decide +kernel)

private def gap34Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-47/64:ℚ) pw272.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-47/64:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw272 (B:=(47/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap35Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (3/128:ℚ) pw159.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw159 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001001000001000 : Fin 3 → ℚ := ![(47045/131072:ℚ), (4173441/8388608:ℚ), (-152909/65536:ℚ)]

private def mixed_001001000001000 : ℚ := (-2889/1024:ℚ)

private def form_001001000001000 : CornerBilinear := cornerBilinearOf 1 shift_001001000001000 mixed_001001000001000

private theorem check_001001000001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001000001000) (cross:=mixed_001001000001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001000001000) (ps:=profiles) box_001001000001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt52 pt53 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw144,pw36,pw173,pw65] (by decide +kernel) (gx:=gap34Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_001001000001001 : RayRectangle := box_00100100000100.half true true

private theorem check_001001000001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000001001 :=
  adaptiveCornerCheck_omitted (r:=box_001001000001001) (main:=1) ![⟨(6234031151745,6234031151768),
    (8451144436577,8451144436606),
    (8347703019937,8347703019968)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(33302640183,33302640187),
    (1112907909340,1112907909388),
    (1316872427980,1316872428031)⟩,⟨(976706313461,976706313479),
    (4362664867607,4362664867675),
    (4110497302741,4110497302810)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100100000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100000100 :=
  adaptiveCornerCheck_split box_00100100000100 true check_001001000001000 check_001001000001001

private def box_00100100000101 : RayRectangle := box_0010010000010.half false true

private def pw273 := cornerPower qLo qHi (1197219/33554432:ℚ) (50774524119,50774524124) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (33405789/33554432:ℚ) (9929878668975,9929878668979) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (24790179/33554432:ℚ) (6189058919157,6189058919180) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (7715677/33554432:ℚ) (973191285962,973191285980) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw263,pw52,![pw273,pw274,pw275,pw276]⟩

private def pw277 := cornerPower qLo qHi (23/32:ℚ) (5924903518724,5924903518747) (HlawkaLower.criticalCornerPowers.2.2.2.2.2.2.1)

private def pw278 := cornerPower qLo qHi (1048755/33554432:ℚ) (41163398304,41163398308) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (33029965/33554432:ℚ) (9753400060303,9753400060308) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (24641715/33554432:ℚ) (6130414986629,6130414986653) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (8388429/33554432:ℚ) (1111073532828,1111073532848) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw277,pw103,![pw278,pw279,pw280,pw281]⟩

private def pw282 := cornerPower qLo qHi (1392555/33554432:ℚ) (64517990058,64517990063) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (33210453/33554432:ℚ) (9838007445376,9838007445380) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (24461227/33554432:ℚ) (6059399356645,6059399356668) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (8044629/33554432:ℚ) (1039768658752,1039768658771) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw277,pw52,![pw282,pw283,pw284,pw285]⟩

private def pw286 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def gap36Cap : ℚ := cornerBlendUpper qHi (-47/64:ℚ) (-23/32:ℚ) pw286.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((-47/64:ℚ):ℝ) ((-23/32:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw286 (B:=(23/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap37Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw159.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw159 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100100000101 : Fin 3 → ℚ := ![(42429/131072:ℚ), (7917105/16777216:ℚ), (-248403/131072:ℚ)]

private def mixed_00100100000101 : ℚ := (-9025/4096:ℚ)

private def form_00100100000101 : CornerBilinear := cornerBilinearOf 1 shift_00100100000101 mixed_00100100000101

private theorem check_00100100000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100100000101) (cross:=mixed_00100100000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100100000101) (ps:=profiles) box_00100100000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt55 pt56 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw36,pw77,pw65] (by decide +kernel) (gx:=gap36Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private theorem check_0010010000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000010 :=
  adaptiveCornerCheck_split box_0010010000010 false check_00100100000100 check_00100100000101

private def box_0010010000011 : RayRectangle := box_001001000001.half false true

private def pw287 := cornerPower qLo qHi (1795971/33554432:ℚ) (96560281249,96560281255) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (32807037/33554432:ℚ) (9649270850462,9649270850468) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (23816067/33554432:ℚ) (5808059054799,5808059054824) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (8689789/33554432:ℚ) (1175000511848,1175000511868) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw248,pw52,![pw287,pw288,pw289,pw290]⟩

private def gap38Cap : ℚ := cornerBlendUpper qHi (-23/32:ℚ) (-11/16:ℚ) pw257.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((-23/32:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw257 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010010000011 : Fin 3 → ℚ := ![(75029/262144:ℚ), (7464971/16777216:ℚ), (-417295/262144:ℚ)]

private def mixed_0010010000011 : ℚ := (-14593/8192:ℚ)

private def form_0010010000011 : CornerBilinear := cornerBilinearOf 1 shift_0010010000011 mixed_0010010000011

private theorem check_0010010000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010010000011) (cross:=mixed_0010010000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010010000011) (ps:=profiles) box_0010010000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt57 pt51 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw36,pw77,pw105] (by decide +kernel) (gx:=gap38Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private theorem check_001001000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000001 :=
  adaptiveCornerCheck_split box_001001000001 false check_0010010000010 check_0010010000011

private theorem check_00100100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100000 :=
  adaptiveCornerCheck_split box_00100100000 true check_001001000000 check_001001000001

private def box_00100100001 : RayRectangle := box_0010010000.half true true

private def box_001001000010 : RayRectangle := box_00100100001.half false false

private theorem check_001001000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000010 :=
  adaptiveCornerCheck_omitted (r:=box_001001000010) (main:=1) ![⟨(6130344405266,6130344405289),
    (8451144436577,8451144436606),
    (8243344026051,8243344026083)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(899171284973,899171284991),
    (4444444444440,4444444444509),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001001000011 : RayRectangle := box_00100100001.half false true

private def box_0010010000110 : RayRectangle := box_001001000011.half true false

private def pw291 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw292 := cornerPower qLo qHi (874345/16777216:ℚ) (92562348445,92562348451) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (16689303/16777216:ℚ) (9917074977526,9917074977530) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (12146537/16777216:ℚ) (5993512309088,5993512309112) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (3844247/16777216:ℚ) (967762626651,967762626669) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw277,pw291,![pw292,pw293,pw294,pw295]⟩

private def pw296 := cornerPower qLo qHi (2163867/33554432:ℚ) (129739287631,129739287638) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (32963429/33554432:ℚ) (9722278054371,9722278054376) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (23659675/33554432:ℚ) (5747725512345,5747725512369) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (8321893/33554432:ℚ) (1097137856959,1097137856978) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw248,pw291,![pw296,pw297,pw298,pw299]⟩

private def gap39Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (3/64:ℚ) pw144.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw144 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010010000110 : Fin 3 → ℚ := ![(72197/262144:ℚ), (7359369/16777216:ℚ), (-182247/131072:ℚ)]

private def mixed_0010010000110 : ℚ := (-11761/8192:ℚ)

private def form_0010010000110 : CornerBilinear := cornerBilinearOf 1 shift_0010010000110 mixed_0010010000110

private theorem check_0010010000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010010000110) (cross:=mixed_0010010000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010010000110) (ps:=profiles) box_0010010000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt59 pt58 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw130,pw36,pw77,pw105] (by decide +kernel) (gx:=gap38Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private def box_0010010000111 : RayRectangle := box_001001000011.half true true

private def box_00100100001110 : RayRectangle := box_0010010000111.half false false

private theorem check_00100100001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100001110 :=
  adaptiveCornerCheck_omitted (r:=box_00100100001110) (main:=1) ![⟨(5823155146076,5823155146100),
    (8243344026051,8243344026083),
    (8138039096533,8138039096566)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(99907920551,99907920557),
    (1669361864012,1669361864069),
    (1975308641971,1975308642033)⟩,⟨(1003074095170,1003074095188),
    (4444444444440,4444444444509),
    (4110497302741,4110497302810)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100100001111 : RayRectangle := box_0010010000111.half false true

private def pw300 := cornerPower qLo qHi (45/64:ℚ) (5722058739749,5722058739773) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (1954641/33554432:ℚ) (110426656587,110426656594) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (33172655/33554432:ℚ) (9820266549649,9820266549653) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (23974737/33554432:ℚ) (5869508711320,5869508711344) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (8006831/33554432:ℚ) (1032036141591,1032036141610) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw300,pw291,![pw301,pw302,pw303,pw304]⟩

private def pw305 := cornerPower qLo qHi (2325685/33554432:ℚ) (145449775231,145449775238) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (33325899/33554432:ℚ) (9892266390894,9892266390898) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (23821493/33554432:ℚ) (5810156490707,5810156490731) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (7635787/33554432:ℚ) (957268594990,957268595008) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw300,pw32,![pw305,pw306,pw307,pw308]⟩

private def pw309 := cornerPower qLo qHi (2539583/33554432:ℚ) (167215634012,167215634019) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (33112001/33554432:ℚ) (9791822651930,9791822651935) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (23511103/33554432:ℚ) (5690624457583,5690624457608) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (7946177/33554432:ℚ) (1019672444197,1019672444216) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw248,pw32,![pw309,pw310,pw311,pw312]⟩

private def gap40Cap : ℚ := cornerBlendUpper qHi (-45/64:ℚ) (-11/16:ℚ) pw257.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((-45/64:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw257 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw313 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.1)

private def gap41Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (1/16:ℚ) pw313.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw313 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100100001111 : Fin 3 → ℚ := ![(33467/131072:ℚ), (7151257/16777216:ℚ), (-79785/65536:ℚ)]

private def mixed_00100100001111 : ℚ := (-73/64:ℚ)

private def form_00100100001111 : CornerBilinear := cornerBilinearOf 1 shift_00100100001111 mixed_00100100001111

private theorem check_00100100001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100100001111) (cross:=mixed_00100100001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100100001111) (ps:=profiles) box_00100100001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt62 pt60 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw130,pw36,pw286,pw65] (by decide +kernel) (gx:=gap40Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private theorem check_0010010000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000111 :=
  adaptiveCornerCheck_split box_0010010000111 false check_00100100001110 check_00100100001111

private theorem check_001001000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000011 :=
  adaptiveCornerCheck_split box_001001000011 true check_0010010000110 check_0010010000111

private theorem check_00100100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100001 :=
  adaptiveCornerCheck_split box_00100100001 false check_001001000010 check_001001000011

private theorem check_0010010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000 :=
  adaptiveCornerCheck_split box_0010010000 true check_00100100000 check_00100100001

private def box_0010010001 : RayRectangle := box_001001000.half false true

private def box_00100100010 : RayRectangle := box_0010010001.half true false

private def pw314 := cornerPower qLo qHi (1321517/16777216:ℚ) (178139679421,178139679429) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (15979987/16777216:ℚ) (9257386288156,9257386288164) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (11282989/16777216:ℚ) (5332338698092,5332338698118) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (4969939/16777216:ℚ) (1453969196813,1453969196835) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw195,pw52,![pw314,pw315,pw316,pw317]⟩

private def gap42Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-5/8:ℚ) pw79.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap43Cap : ℚ := 4*(pw103.cert.values.hi)

private theorem gap43 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_uniform pw103 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00100100010 : Fin 3 → ℚ := ![(30971/131072:ℚ), (6877199/16777216:ℚ), (-689359/524288:ℚ)]

private def mixed_00100100010 : ℚ := (-46255/32768:ℚ)

private def form_00100100010 : CornerBilinear := cornerBilinearOf 1 shift_00100100010 mixed_00100100010

private theorem check_00100100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100100010) (cross:=mixed_00100100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100100010) (ps:=profiles) box_00100100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt58 pt38 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw130,pw36,pw77,pw66] (by decide +kernel) (gx:=gap42Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private def box_00100100011 : RayRectangle := box_0010010001.half true true

private def pw318 := cornerPower qLo qHi (427453/4194304:ℚ) (267965761837,267965761846) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (4028995/4194304:ℚ) (9382563678576,9382563678583) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (2786749/4194304:ℚ) (5230832436811,5230832436837) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (1145411/4194304:ℚ) (1278082618249,1278082618270) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw195,pw32,![pw318,pw319,pw320,pw321]⟩

private def gap44Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw144.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw144 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100100011 : Fin 3 → ℚ := ![(234491/1048576:ℚ), (3384961/8388608:ℚ), (-291041/262144:ℚ)]

private def mixed_00100100011 : ℚ := (-16489/16384:ℚ)

private def form_00100100011 : CornerBilinear := cornerBilinearOf 1 shift_00100100011 mixed_00100100011

private theorem check_00100100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100100011) (cross:=mixed_00100100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100100011) (ps:=profiles) box_00100100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt63 pt64 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw104,pw36,pw286,pw54] (by decide +kernel) (gx:=gap42Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private theorem check_0010010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010001 :=
  adaptiveCornerCheck_split box_0010010001 true check_00100100010 check_00100100011

private theorem check_001001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000 :=
  adaptiveCornerCheck_split box_001001000 false check_0010010000 check_0010010001

private def box_001001001 : RayRectangle := box_00100100.half true true

private def box_0010010010 : RayRectangle := box_001001001.half false false

private theorem check_0010010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010010 :=
  adaptiveCornerCheck_omitted (r:=box_0010010010) (main:=1) ![⟨(5924903518724,5924903518747),
    (8451144436577,8451144436606),
    (8031758343689,8031758343724)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010010011 : RayRectangle := box_001001001.half false true

private def box_00100100110 : RayRectangle := box_0010010011.half false false

private def box_001001001100 : RayRectangle := box_00100100110.half true false

private def pw322 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (HlawkaLower.criticalCornerPowers.2.2.2.1.1)

private def pw323 := cornerPower qLo qHi (827471/8388608:ℚ) (254464609392,254464609401) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (8347569/8388608:ℚ) (9922571014619,9922571014623) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (5808207/8388608:ℚ) (5584241616430,5584241616455) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (1793969/8388608:ℚ) (867507620470,867507620488) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw248,pw322,![pw323,pw324,pw325,pw326]⟩

private def pw327 := cornerPower qLo qHi (21/32:ℚ) (5129342821721,5129342821747) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (2975031/33554432:ℚ) (214886880378,214886880386) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (32676553/33554432:ℚ) (9588513621506,9588513621511) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (22897975/33554432:ℚ) (5457214341314,5457214341339) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (8559305/33554432:ℚ) (1147159210829,1147159210848) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw327,pw32,![pw328,pw329,pw330,pw331]⟩

private def pw332 := cornerPower qLo qHi (1879447/16777216:ℚ) (311309444867,311309444878) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (16470633/16777216:ℚ) (9711919532852,9711919532857) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (11316631/16777216:ℚ) (5357560306485,5357560306511) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (3887721/16777216:ℚ) (985166184326,985166184344) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw327,pw322,![pw332,pw333,pw334,pw335]⟩

private def pw336 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def gap45Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-21/32:ℚ) pw336.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-21/32:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw336 (B:=(21/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap46Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (3/32:ℚ) pw125.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw125 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001001001100 : Fin 3 → ℚ := ![(28991/131072:ℚ), (6795107/16777216:ℚ), (-544377/524288:ℚ)]

private def mixed_001001001100 : ℚ := (-6781/8192:ℚ)

private def form_001001001100 : CornerBilinear := cornerBilinearOf 1 shift_001001001100 mixed_001001001100

private theorem check_001001001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001001100) (cross:=mixed_001001001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001001100) (ps:=profiles) box_001001001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt66 pt67 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw104,pw36,pw286,pw105] (by decide +kernel) (gx:=gap45Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel) hx hy)

private def box_001001001101 : RayRectangle := box_00100100110.half true true

private theorem check_001001001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001001101 :=
  adaptiveCornerCheck_omitted (r:=box_001001001101) (main:=1) ![⟨(5324253436601,5324253436627),
    (8031758343689,8031758343724),
    (7816141442623,7816141442661)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(899171284973,899171284991),
    (4444444444440,4444444444509),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100110 :=
  adaptiveCornerCheck_split box_00100100110 true check_001001001100 check_001001001101

private def box_00100100111 : RayRectangle := box_0010010011.half false true

private def pw337 := cornerPower qLo qHi (71251/524288:ℚ) (422851486933,422851486945) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (518573/524288:ℚ) (9827782857059,9827782857063) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (349779/524288:ℚ) (5265035901851,5265035901876) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (108973/524288:ℚ) (829197019206,829197019223) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw327,pw78,![pw337,pw338,pw339,pw340]⟩

private def pw341 := cornerPower qLo qHi (2513189/16777216:ℚ) (493408635289,493408635302) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (16361179/16777216:ℚ) (9609825656339,9609825656345) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (10901797/16777216:ℚ) (5049640491074,5049640491100) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (3778267/16777216:ℚ) (941568856942,941568856960) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw195,pw78,![pw341,pw342,pw343,pw344]⟩

private def gap47Cap : ℚ := cornerBlendUpper qHi (-21/32:ℚ) (-5/8:ℚ) pw79.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((-21/32:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap48Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw125.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw125 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100100111 : Fin 3 → ℚ := ![(12677/65536:ℚ), (3253453/8388608:ℚ), (-496299/524288:ℚ)]

private def mixed_00100100111 : ℚ := (-21721/32768:ℚ)

private def form_00100100111 : CornerBilinear := cornerBilinearOf 1 shift_00100100111 mixed_00100100111

private theorem check_00100100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100100111) (cross:=mixed_00100100111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100100111) (ps:=profiles) box_00100100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt69 pt65 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw193,pw36,pw257,pw105] (by decide +kernel) (gx:=gap47Cap) (gy:=gap48Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel) hx hy)

private theorem check_0010010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010011 :=
  adaptiveCornerCheck_split box_0010010011 false check_00100100110 check_00100100111

private theorem check_001001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001001 :=
  adaptiveCornerCheck_split box_001001001 false check_0010010010 check_0010010011

private theorem check_00100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100 :=
  adaptiveCornerCheck_split box_00100100 true check_001001000 check_001001001

private def box_00100101 : RayRectangle := box_0010010.half false true

private def box_001001010 : RayRectangle := box_00100101.half true false

private def pw345 := cornerPower qLo qHi (5272421/33554432:ℚ) (532233908752,532233908765) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (30379163/33554432:ℚ) (8542218782048,8542218782060) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (19952485/33554432:ℚ) (4387227155568,4387227155595) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (11504795/33554432:ℚ) (1833145285021,1833145285045) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw3,pw32,![pw345,pw346,pw347,pw348]⟩

private def gap49Cap : ℚ := 4*(pw52.cert.values.hi)

private theorem gap49 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_uniform pw52 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_001001010 : Fin 3 → ℚ := ![(5383/32768:ℚ), (6122079/16777216:ℚ), (-122487/131072:ℚ)]

private def mixed_001001010 : ℚ := (-100157/131072:ℚ)

private def form_001001010 : CornerBilinear := cornerBilinearOf 1 shift_001001010 mixed_001001010

private theorem check_001001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001010) (cross:=mixed_001001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001010) (ps:=profiles) box_001001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt65 pt39 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw16,pw257,pw56] (by decide +kernel) (gx:=gap26Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel) hx hy)

private def box_001001011 : RayRectangle := box_00100101.half true true

private def pw349 := cornerPower qLo qHi (6947599/33554432:ℚ) (824176329511,824176329528) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (30801137/33554432:ℚ) (8731042704984,8731042704995) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (19530511/33554432:ℚ) (4241078407877,4241078407904) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (9829617/33554432:ℚ) (1428489071358,1428489071380) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw3,pw78,![pw349,pw350,pw351,pw352]⟩

private def shift_001001011 : Fin 3 → ℚ := ![(312779/2097152:ℚ), (6042481/16777216:ℚ), (-450149/524288:ℚ)]

private def mixed_001001011 : ℚ := (-8553/16384:ℚ)

private def form_001001011 : CornerBilinear := cornerBilinearOf 1 shift_001001011 mixed_001001011

private theorem check_001001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001011) (cross:=mixed_001001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001011) (ps:=profiles) box_001001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt70 pt71 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw110,pw36,pw257,pw66] (by decide +kernel) (gx:=gap26Cap) (gy:=gap48Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel) hx hy)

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

private def box_001001110 : RayRectangle := box_00100111.half false false

private def box_0010011100 : RayRectangle := box_001001110.half true false

private theorem check_0010011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010011100 :=
  adaptiveCornerCheck_omitted (r:=box_0010011100) (main:=1) ![⟨(4376936354876,4376936354903),
    (7596218781107,7596218781148),
    (7142184228789,7142184228836)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(527515193131,527515193144),
    (2962962962958,2962962963027),
    (3756064194031,3756064194101)⟩,⟨(1111111111109,1111111111128),
    (5064145854069,5064145854135),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010011101 : RayRectangle := box_001001110.half true true

private theorem check_0010011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010011101 :=
  adaptiveCornerCheck_omitted (r:=box_0010011101) (main:=1) ![⟨(4376936354876,4376936354903),
    (7596218781107,7596218781148),
    (7142184228789,7142184228836)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001110 :=
  adaptiveCornerCheck_split box_001001110 true check_0010011100 check_0010011101

private def box_001001111 : RayRectangle := box_00100111.half false true

private def pw353 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.1)

private def pw354 := cornerPower qLo qHi (5976461/33554432:ℚ) (649199837730,649199837745) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (31772275/33554432:ℚ) (9171363072908,9171363072916) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (20656525/33554432:ℚ) (4635110418249,4635110418276) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (8703603/33554432:ℚ) (1177962403056,1177962403076) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw353,pw78,![pw354,pw355,pw356,pw357]⟩

private def pw358 := cornerPower qLo qHi (9377343/33554432:ℚ) (1325725682711,1325725682732) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (32565697/33554432:ℚ) (9537007137736,9537007137742) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (19863103/33554432:ℚ) (4356117698565,4356117698592) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (5302721/33554432:ℚ) (537089955674,537089955688) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw353,pw13,![pw358,pw359,pw360,pw361]⟩

private def pw362 := cornerPower qLo qHi (2598201/8388608:ℚ) (1560367505528,1560367505550) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (7887559/8388608:ℚ) (9069984922548,9069984922557) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (4695353/8388608:ℚ) (3986163722829,3986163722856) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (1596103/8388608:ℚ) (720825396689,720825396705) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw362,pw363,pw364,pw365]⟩

private def gap50Cap : ℚ := cornerBlendUpper qHi (-9/16:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap50 : MomentBlendGap criticalQ ((-9/16:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001001111 : Fin 3 → ℚ := ![(121761/1048576:ℚ), (2930151/8388608:ℚ), (-1702637/2097152:ℚ)]

private def mixed_001001111 : ℚ := (-44323/131072:ℚ)

private def form_001001111 : CornerBilinear := cornerBilinearOf 1 shift_001001111 mixed_001001111

private theorem check_001001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001111) (cross:=mixed_001001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001111) (ps:=profiles) box_001001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt73 pt74 pt72 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw54,pw36,pw79,pw54] (by decide +kernel) (gx:=gap50Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private theorem check_00100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100111 :=
  adaptiveCornerCheck_split box_00100111 false check_001001110 check_001001111

private theorem check_0010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010011 :=
  adaptiveCornerCheck_split box_0010011 false check_00100110 check_00100111

private theorem check_001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_split box_001001 true check_0010010 check_0010011

private theorem check_00100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 false check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half true true

private def box_001010 : RayRectangle := box_00101.half false false

private def pw366 := cornerPower qLo qHi (5467825/16777216:ℚ) (1691505345534,1691505345557) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (19697999/16777216:ℚ) (12896604965015,12896604965040) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (13856433/16777216:ℚ) (7384815034379,7384815034397) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw366,pw367,pw368,pw366]⟩

private def pw369 := cornerPower qLo qHi (7868813/33554432:ℚ) (1003982542612,1003982542631) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (34074227/33554432:ℚ) (10246638178102,10246638178107) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (24646029/33554432:ℚ) (6132116127634,6132116127657) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (519795/33554432:ℚ) (13531569333,13531569337) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw68,pw13,![pw369,pw370,pw371,pw372]⟩

private def pw373 := cornerPower qLo qHi (14796193/33554432:ℚ) (2731413721884,2731413721911) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (35535455/33554432:ℚ) (10951776400357,10951776400367) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (23184801/33554432:ℚ) (5565956242858,5565956242882) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (6407585/33554432:ℚ) (724976571262,724976571278) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw68,pw3,![pw373,pw374,pw375,pw376]⟩

private def gap51Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw77.cert.values.hi

private theorem gap51 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_separated pw77 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap52Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw65.cert.values.hi

private theorem gap52 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_separated pw65 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw377 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.1)

private def shift_001010 : Fin 3 → ℚ := ![(943657/4194304:ℚ), (3041921/8388608:ℚ), (-227995/262144:ℚ)]

private def mixed_001010 : ℚ := (-76237/262144:ℚ)

private def form_001010 : CornerBilinear := cornerBilinearOf 1 shift_001010 mixed_001010

private theorem check_001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001010) (cross:=mixed_001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001010) (ps:=profiles) box_001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt76 pt77 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw35,pw377,pw15,pw66] (by decide +kernel) (gx:=gap51Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel) hx hy)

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

private def pw378 := cornerPower qLo qHi (12550209/16777216:ℚ) (6312268462135,6312268462158) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (21004223/16777216:ℚ) (14278128921377,14278128921414) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw378,pw379,pw378,pw378]⟩

private def pw380 := cornerPower qLo qHi (29274451/33554432:ℚ) (8055144350089,8055144350104) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (37834413/33554432:ℚ) (12095821302687,12095821302706) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (20885843/33554432:ℚ) (4716931584766,4716931584793) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw68,pw0,![pw380,pw381,pw382,pw382]⟩

private def gap53Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap53 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw383 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.1)

private def shift_00110 : Fin 3 → ℚ := ![(647251/4194304:ℚ), (2909061/8388608:ℚ), (-878765/1048576:ℚ)]

private def mixed_00110 : ℚ := (-156745/1048576:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 1 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt76 pt79 pt78 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw383,pw149,pw77] (by decide +kernel) (gx:=gap51Cap) (gy:=gap53Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel) hx hy)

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

private def pw384 := cornerPower qLo qHi (17995711/33554432:ℚ) (3725112981763,3725112981791) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (23947329/33554432:ℚ) (5858877102798,5858877102822) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (43161535/33554432:ℚ) (14904275806407,14904275806450) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw384,pw384,pw385,pw386]⟩

private def pw387 := cornerPower qLo qHi (4062863/33554432:ℚ) (352143606611,352143606622) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (20840079/33554432:ℚ) (4700560704334,4700560704361) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (21102961/33554432:ℚ) (4794885684881,4794885684907) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (29228687/33554432:ℚ) (8035194994272,8035194994287) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw387,pw388,pw389,pw390]⟩

private def pw391 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.1)

private def shift_01000 : Fin 3 → ℚ := ![(371731/2097152:ℚ), (3456389/16777216:ℚ), (-5417713/8388608:ℚ)]

private def mixed_01000 : ℚ := (126527/2097152:ℚ)

private def form_01000 : CornerBilinear := cornerBilinearOf 1 shift_01000 mixed_01000

private theorem check_01000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01000) (cross:=mixed_01000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01000) (ps:=profiles) box_01000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt81 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw336,pw77,pw33,pw391] (by decide +kernel) (gx:=gap8Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_01001 : RayRectangle := box_0100.half true true

private def pw392 := cornerPower qLo qHi (7800661/33554432:ℚ) (990235424548,990235424566) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (25753771/33554432:ℚ) (6574662226657,6574662226678) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (16189269/33554432:ℚ) (3150093652139,3150093652166) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (17365163/33554432:ℚ) (3520368684459,3520368684486) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw13,pw176,![pw392,pw393,pw394,pw395]⟩

private def gap54Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap54 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01001 : Fin 3 → ℚ := ![(9555/1048576:ℚ), (4820471/16777216:ℚ), (-4053631/8388608:ℚ)]

private def mixed_01001 : ℚ := (-578715/2097152:ℚ)

private def form_01001 : CornerBilinear := cornerBilinearOf 1 shift_01001 mixed_01001

private theorem check_01001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01001) (cross:=mixed_01001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01001) (ps:=profiles) box_01001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt39 pt82 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw65,pw15,pw173,pw33] (by decide +kernel) (gx:=gap8Cap) (gy:=gap54Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel) hx hy)

private theorem check_0100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_split box_0100 true check_01000 check_01001

private def box_0101 : RayRectangle := box_010.half false true

private def pw396 := cornerPower qLo qHi (3576135/8388608:ℚ) (2588966511468,2588966511495) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (4812473/8388608:ℚ) (4144902530820,4144902530848) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (11964743/8388608:ℚ) (17555878791969,17555878792038) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw176,pw0,![pw396,pw396,pw397,pw398]⟩

private def pw399 := cornerPower qLo qHi (2999273/8388608:ℚ) (1959018849456,1959018849481) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (5389335/8388608:ℚ) (4959546587732,4959546587758) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw176,pw176,![pw399,pw400,pw399,pw400]⟩

private def gap55Cap : ℚ := 4*(pw78.cert.values.hi)

private theorem gap55 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentBlendGap_rational_uniform pw78 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap56Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap56 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw401 := cornerPower (2-qHi) (2-qLo) (16/23:ℚ) (8601750288023,8601750288059) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.1)

private def shift_0101 : Fin 3 → ℚ := ![(-2127/4194304:ℚ), (1195031/4194304:ℚ), (-148819/262144:ℚ)]

private def mixed_0101 : ℚ := (-126315/1048576:ℚ)

private def form_0101 : CornerBilinear := cornerBilinearOf 1 shift_0101 mixed_0101

private theorem check_0101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101) (cross:=mixed_0101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101) (ps:=profiles) box_0101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt81 pt83 pt84 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw194,pw173,pw286,pw401] (by decide +kernel) (gx:=gap55Cap) (gy:=gap56Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel) hx hy)

private theorem check_010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def box_011000 : RayRectangle := box_01100.half true false

private def pw402 := cornerPower qLo qHi (3649295/8388608:ℚ) (2673414406730,2673414406757) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (6836465/8388608:ℚ) (7230409886692,7230409886711) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (2642161/8388608:ℚ) (1602417864124,1602417864147) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw402,pw403,pw402,pw404]⟩

private def gap57Cap : ℚ := 4*(pw78.cert.values.hi)

private theorem gap57 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap57Cap:ℝ) :=
  momentBlendGap_rational_uniform pw78 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_011000 : Fin 3 → ℚ := ![(9555/1048576:ℚ), (4820471/16777216:ℚ), (-2650507/4194304:ℚ)]

private def mixed_011000 : ℚ := (-12073/262144:ℚ)

private def form_011000 : CornerBilinear := cornerBilinearOf 1 shift_011000 mixed_011000

private theorem check_011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011000) (cross:=mixed_011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011000) (ps:=profiles) box_011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt75 pt83 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw16,pw79,pw38] (by decide +kernel) (gx:=gap8Cap) (gy:=gap57Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) hp (by decide +kernel) hx hy)

private def box_011001 : RayRectangle := box_01100.half true true

private def pw405 := cornerPower qLo qHi (2189577/4194304:ℚ) (3569156488167,3569156488195) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (4101879/4194304:ℚ) (9652998163782,9652998163787) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (92425/4194304:ℚ) (23654974026,23654974030) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw405,pw406,pw405,pw407]⟩

private def pw408 := cornerPower qLo qHi (10891433/16777216:ℚ) (5042033936682,5042033936708) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (14274391/16777216:ℚ) (7740969815234,7740969815251) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (6697129/16777216:ℚ) (2332746002556,2332746002582) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (1691479/16777216:ℚ) (263426164503,263426164513) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw408,pw409,pw410,pw411]⟩

private def shift_011001 : Fin 3 → ℚ := ![(25901/2097152:ℚ), (1305805/4194304:ℚ), (-381657/524288:ℚ)]

private def mixed_011001 : ℚ := (-30937/524288:ℚ)

private def form_011001 : CornerBilinear := cornerBilinearOf 1 shift_011001 mixed_011001

private theorem check_011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011001) (cross:=mixed_011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011001) (ps:=profiles) box_011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt87 pt86 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw336,pw36,pw194,pw66] (by decide +kernel) (gx:=gap8Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel) hx hy)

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

private def pw412 := cornerPower qLo qHi (26264601/33554432:ℚ) (6782552139107,6782552139127) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (24067047/33554432:ℚ) (5905368207562,5905368207586) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (9487385/33554432:ℚ) (1350467806780,1350467806801) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (7289831/33554432:ℚ) (889443692093,889443692110) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw176,pw3,![pw412,pw413,pw414,pw415]⟩

private def gap58Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap58 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap58Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01110 : Fin 3 → ℚ := ![(-2127/4194304:ℚ), (1195031/4194304:ℚ), (-5878901/8388608:ℚ)]

private def mixed_01110 : ℚ := (-35663/262144:ℚ)

private def form_01110 : CornerBilinear := cornerBilinearOf 1 shift_01110 mixed_01110

private theorem check_01110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01110) (cross:=mixed_01110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01110) (ps:=profiles) box_01110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt83 pt88 pt85 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw124,pw33,pw14,pw336] (by decide +kernel) (gx:=gap55Cap) (gy:=gap58Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) hp (by decide +kernel) hx hy)

private def box_01111 : RayRectangle := box_0111.half true true

private def pw416 := cornerPower qLo qHi (2285271/2097152:ℚ) (11458597468221,11458597468234) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (1909033/2097152:ℚ) (8616034328184,8616034328196) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (712407/2097152:ℚ) (1806376772216,1806376772240) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw416,pw417,pw418,pw418]⟩

private def pw419 := cornerPower qLo qHi (20672847/16777216:ℚ) (13922749996758,13922749996792) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (12881585/16777216:ℚ) (6578465693287,6578465693309) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (3895631/16777216:ℚ) (988345020699,988345020718) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw176,pw0,![pw419,pw420,pw421,pw421]⟩

private def pw422 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def shift_01111 : Fin 3 → ℚ := ![(381/131072:ℚ), (1398427/4194304:ℚ), (-6692485/8388608:ℚ)]

private def mixed_01111 : ℚ := (-299623/2097152:ℚ)

private def form_01111 : CornerBilinear := cornerBilinearOf 1 shift_01111 mixed_01111

private theorem check_01111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01111) (cross:=mixed_01111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01111) (ps:=profiles) box_01111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt88 pt90 pt89 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw422,pw53,pw56,pw66] (by decide +kernel) (gx:=gap55Cap) (gy:=gap53Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel) hx hy)

private theorem check_0111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_split box_0111 true check_01110 check_01111

private theorem check_011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw423 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw424 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt92 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw423,pw423,pw423,pw424]⟩

private def pw425 := cornerPower qLo qHi (64194231/33554432:ℚ) (27961278013987,27961278014183) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (2914633/33554432:ℚ) (208013566855,208013566863) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw425,pw426,pw426,pw426]⟩

private def gap59Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap59 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap59Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap60Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap60 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap60Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw427 := cornerPower (2-qHi) (2-qLo) (16/31:ℚ) (7599480737076,7599480737133) (by decide +kernel)

private def pw428 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw429 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(-1812325/16777216:ℚ), (3256639/16777216:ℚ), (-11047901/16777216:ℚ)]

private def mixed_1 : ℚ := (-1064749/4194304:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 1 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt84 pt91 pt92 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw427,pw173,pw428,pw429] (by decide +kernel) (gx:=gap59Cap) (gy:=gap60Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 1 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(223/1584:ℚ), (3241/7920:ℚ), (9/20:ℚ), (0:ℚ)], ![(223/1600:ℚ), (3241/8000:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (421/990:ℚ), (9/20:ℚ), (0:ℚ)], ![(247/2000:ℚ), (421/1000:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (3241/7920:ℚ), (3691/7920:ℚ), (0:ℚ)], ![(247/2000:ℚ), (3241/8000:ℚ), (3691/8000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(9/20:ℚ), (3241/7920:ℚ), (223/1584:ℚ)], ![(92687343880297/209088000000000:ℚ), (3753241301741497/9199872000000000:ℚ), (91225837835029/613324800000000:ℚ)], ![(9/20:ℚ), (421/990:ℚ), (247/1980:ℚ)], ![(5804421346729/13068000000000:ℚ), (10131432360953/23958000000000:ℚ), (19110771020263/143748000000000:ℚ)], ![(3691/7920:ℚ), (3241/7920:ℚ), (247/1980:ℚ)], ![(468045949639619/1022208000000000:ℚ), (418093328169569/1022208000000000:ℚ), (34017180547703/255552000000000:ℚ)]]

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


end HlawkaExplicitHighZeroBox11101Ray1
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox10011010Ray1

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

private def box_0000000010000 : RayRectangle := box_000000001000.half true false

private theorem check_0000000010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000010000 :=
  adaptiveCornerCheck_omitted (r:=box_0000000010000) (main:=1) ![⟨(9876458053070,9876458053074),
    (10000000000000,10000000000000),
    (9908301040253,9908301040258)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7864698390614,7864698390629),
    (9248618931175,9248618931191),
    (9053944576526,9053944576545)⟩,⟨(7978319795984,7978319795999),
    (9344872755736,9344872755750),
    (9053944576526,9053944576545)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0000000010001 : RayRectangle := box_000000001000.half true true

private theorem check_0000000010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000010001 :=
  adaptiveCornerCheck_omitted (r:=box_0000000010001) (main:=1) ![⟨(9876458053070,9876458053074),
    (10000000000000,10000000000000),
    (9908301040253,9908301040258)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7416262031325,7416262031343),
    (9053944576526,9053944576545),
    (8856253776909,8856253776931)⟩,⟨(7527459094576,7527459094594),
    (9151649036351,9151649036368),
    (8856253776909,8856253776931)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000000001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000001000 :=
  adaptiveCornerCheck_split box_000000001000 true check_0000000010000 check_0000000010001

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

private def pw44 := cornerPower qLo qHi (25/32:ℚ) (6762016379352,6762016379372) (HlawkaLower.criticalCornerPowers.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw45 := cornerPower qLo qHi (26165149/33554432:ℚ) (6741891579708,6741891579729) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (33505181/33554432:ℚ) (9976746001971,9976746001974) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (33079395/33554432:ℚ) (9776544546197,9776544546202) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (26689437/33554432:ℚ) (6957258157967,6957258157987) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw21,pw44,![pw45,pw46,pw47,pw48]⟩

private def pw49 := cornerPower qLo qHi (25907801/33554432:ℚ) (6637095390184,6637095390205) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (33247833/33554432:ℚ) (9855563768312,9855563768316) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (32812455/33554432:ℚ) (9651796694073,9651796694078) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (26956377/33554432:ℚ) (7067869127635,7067869127654) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw31,pw44,![pw49,pw50,pw51,pw52]⟩

private def pw53 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.1)

private def pw54 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-25/32:ℚ) pw54.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-25/32:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw54 (B:=(25/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw55 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0000000010110 : Fin 3 → ℚ := ![(3373/131072:ℚ), (1776683/8388608:ℚ), (-402755/524288:ℚ)]

private def mixed_0000000010110 : ℚ := (39/4096:ℚ)

private def form_0000000010110 : CornerBilinear := cornerBilinearOf 1 shift_0000000010110 mixed_0000000010110

private theorem check_0000000010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000000010110) (cross:=mixed_0000000010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000000010110) (ps:=profiles) box_0000000010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt8 pt7 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw19,pw19,pw55] (by decide +kernel) (gx:=gap2Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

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

private def pw56 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw57 := cornerPower qLo qHi (6244365/8388608:ℚ) (6263329226755,6263329226777) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (8341517/8388608:ℚ) (9911171404499,9911171404502) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (8173555/8388608:ℚ) (9596731609812,9596731609818) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (6506509/8388608:ℚ) (6685167313191,6685167313212) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw31,pw56,![pw57,pw58,pw59,pw60]⟩

private def pw61 := cornerPower qLo qHi (3057871/4194304:ℚ) (6060082919007,6060082919030) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (4106447/4194304:ℚ) (9670041942136,9670041942142) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (4020017/4194304:ℚ) (9349447504731,9349447504739) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (3320015/4194304:ℚ) (6903905383339,6903905383359) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw7,pw56,![pw61,pw62,pw63,pw64]⟩

private def gap5Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw16.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw65 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap6Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw65.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw65 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000000011 : Fin 3 → ℚ := ![(829/32768:ℚ), (1765473/8388608:ℚ), (-1615261/2097152:ℚ)]

private def mixed_0000000011 : ℚ := (289/32768:ℚ)

private def form_0000000011 : CornerBilinear := cornerBilinearOf 1 shift_0000000011 mixed_0000000011

private theorem check_0000000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000000011) (cross:=mixed_0000000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000000011) (ps:=profiles) box_0000000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt10 pt3 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw19,pw19,pw43] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_000000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000001 :=
  adaptiveCornerCheck_split box_000000001 false check_0000000010 check_0000000011

private theorem check_00000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000000 :=
  adaptiveCornerCheck_split box_00000000 true check_000000000 check_000000001

private def box_00000001 : RayRectangle := box_0000000.half false true

private def pw66 := cornerPower qLo qHi (15457059/16777216:ℚ) (8781857387279,8781857387289) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (16000221/16777216:ℚ) (9275971755294,9275971755302) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (17554211/16777216:ℚ) (10743916161165,10743916161173) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw66,pw66,pw67,pw68]⟩

private def pw69 := cornerPower qLo qHi (5858517/8388608:ℚ) (5661100306691,5661100306715) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (7955669/8388608:ℚ) (9194432941816,9194432941824) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (7772971/8388608:ℚ) (8862030074721,8862030074731) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (6907093/8388608:ℚ) (7349160446230,7349160446248) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw3,pw56,![pw69,pw70,pw71,pw72]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw18.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw73 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.1)

private def gap8Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw65.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw65 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw74 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def shift_00000001 : Fin 3 → ℚ := ![(12193/524288:ℚ), (1716237/8388608:ℚ), (-1631883/2097152:ℚ)]

private def mixed_00000001 : ℚ := (785/131072:ℚ)

private def form_00000001 : CornerBilinear := cornerBilinearOf 1 shift_00000001 mixed_00000001

private theorem check_00000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000001) (cross:=mixed_00000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000001) (ps:=profiles) box_00000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt11 pt12 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw41,pw19,pw19,pw74] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_0000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000 :=
  adaptiveCornerCheck_split box_0000000 false check_00000000 check_00000001

private def box_0000001 : RayRectangle := box_000000.half true true

private def box_00000010 : RayRectangle := box_0000001.half false false

private def box_000000100 : RayRectangle := box_00000010.half true false

private def box_0000001000 : RayRectangle := box_000000100.half false false

private def box_00000010000 : RayRectangle := box_0000001000.half true false

private theorem check_00000010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010000 :=
  adaptiveCornerCheck_omitted (r:=box_00000010000) (main:=1) ![⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5924903518724,5924903518747),
    (8451144436577,8451144436606),
    (8031758343689,8031758343724)⟩,⟨(6130344405266,6130344405289),
    (8655380965571,8655380965596),
    (8031758343689,8031758343724)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00000010001 : RayRectangle := box_0000001000.half true true

private theorem check_00000010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010001 :=
  adaptiveCornerCheck_omitted (r:=box_00000010001) (main:=1) ![⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5129342821721,5129342821747),
    (8031758343689,8031758343724),
    (7596218781107,7596218781148)⟩,⟨(5324253436601,5324253436627),
    (8243344026051,8243344026083),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0000001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001000 :=
  adaptiveCornerCheck_split box_0000001000 true check_00000010000 check_00000010001

private def box_0000001001 : RayRectangle := box_000000100.half false true

private def box_00000010010 : RayRectangle := box_0000001001.half true false

private def box_000000100100 : RayRectangle := box_00000010010.half false false

private def box_0000001001000 : RayRectangle := box_000000100100.half true false

private def pw75 := cornerPower qLo qHi (23/32:ℚ) (5924903518724,5924903518747) (HlawkaLower.criticalCornerPowers.2.2.2.2.2.2.1)

private def pw76 := cornerPower qLo qHi (24048731/33554432:ℚ) (5898246615197,5898246615221) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (33485915/33554432:ℚ) (9967654943677,9967654943680) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (32574373/33554432:ℚ) (9541034531591,9541034531597) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (25097307/33554432:ℚ) (6311028501877,6311028501899) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw31,pw75,![pw76,pw77,pw78,pw79]⟩

private def pw80 := cornerPower qLo qHi (61/64:ℚ) (9267301907931,9267301907939) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (24720211/33554432:ℚ) (6161395579636,6161395579659) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (33108819/33554432:ℚ) (9790331283065,9790331283069) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (32427181/33554432:ℚ) (9472793137658,9472793137665) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (26293075/33554432:ℚ) (6794210230924,6794210230944) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw80,pw56,![pw81,pw82,pw83,pw84]⟩

private def pw85 := cornerPower qLo qHi (11895797/16777216:ℚ) (5798602420015,5798602420039) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (16614389/16777216:ℚ) (9846612733191,9846612733195) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (16153611/16777216:ℚ) (9417311369909,9417311369915) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (12682229/16777216:ℚ) (6417834795888,6417834795910) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw80,pw75,![pw85,pw86,pw87,pw88]⟩

private def pw89 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private def gap9Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-61/64:ℚ) pw89.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-61/64:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw89 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw90 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def gap10Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-23/32:ℚ) pw90.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-23/32:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw90 (B:=(23/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000001001000 : Fin 3 → ℚ := ![(7583/262144:ℚ), (1841199/8388608:ℚ), (-397497/524288:ℚ)]

private def mixed_0000001001000 : ℚ := (7/512:ℚ)

private def form_0000001001000 : CornerBilinear := cornerBilinearOf 1 shift_0000001001000 mixed_0000001001000

private theorem check_0000001001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000001001000) (cross:=mixed_0000001001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000001001000) (ps:=profiles) box_0000001001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt14 pt15 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw65,pw19,pw19,pw42] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_0000001001001 : RayRectangle := box_000000100100.half true true

private def box_00000010010010 : RayRectangle := box_0000001001001.half false false

private theorem check_00000010010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010010010 :=
  adaptiveCornerCheck_omitted (r:=box_00000010010010) (main:=1) ![⟨(9448544411521,9448544411527),
    (9815995952123,9815995952130),
    (9769611793167,9769611793174)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5722058739749,5722058739773),
    (8243344026051,8243344026083),
    (8031758343689,8031758343724)⟩,⟨(6182107549656,6182107549679),
    (8502529524126,8502529524154),
    (8243344026051,8243344026083)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00000010010011 : RayRectangle := box_0000001001001.half false true

private def pw91 := cornerPower qLo qHi (123/128:ℚ) (9387986332496,9387986332503) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (11960081/16777216:ℚ) (5848346000434,5848346000458) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (16678673/16777216:ℚ) (9907065377284,9907065377288) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (16220399/16777216:ℚ) (9479098682531,9479098682537) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (12615441/16777216:ℚ) (6364348757585,6364348757607) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw91,pw75,![pw92,pw93,pw94,pw95]⟩

private def pw96 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw97 := cornerPower qLo qHi (11496595/16777216:ℚ) (5493224568785,5493224568811) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (16739475/16777216:ℚ) (9964369118030,9964369118034) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (16159597/16777216:ℚ) (9422843088509,9422843088515) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (12151955/16777216:ℚ) (5997750139450,5997750139474) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw91,pw96,![pw97,pw98,pw99,pw100]⟩

private def pw101 := cornerPower qLo qHi (22864689/33554432:ℚ) (5444646236039,5444646236064) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (33350449/33554432:ℚ) (9903818943929,9903818943933) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (32185551/33554432:ℚ) (9361160758045,9361160758052) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (24437553/33554432:ℚ) (6050107146895,6050107146918) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw80,pw96,![pw101,pw102,pw103,pw104]⟩

private def pw105 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap11Cap : ℚ := cornerBlendUpper qHi (-123/128:ℚ) (-61/64:ℚ) pw89.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-123/128:ℚ):ℝ) ((-61/64:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw89 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw106 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def gap12Cap : ℚ := cornerBlendUpper qHi (-23/32:ℚ) (-11/16:ℚ) pw106.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-23/32:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw106 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00000010010011 : Fin 3 → ℚ := ![(4045/131072:ℚ), (3752701/16777216:ℚ), (-394443/524288:ℚ)]

private def mixed_00000010010011 : ℚ := (67/4096:ℚ)

private def form_00000010010011 : CornerBilinear := cornerBilinearOf 1 shift_00000010010011 mixed_00000010010011

private theorem check_00000010010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000010010011) (cross:=mixed_00000010010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000010010011) (ps:=profiles) box_00000010010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt18 pt16 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw19,pw41,pw54] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_0000001001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001001001 :=
  adaptiveCornerCheck_split box_0000001001001 false check_00000010010010 check_00000010010011

private theorem check_000000100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000100100 :=
  adaptiveCornerCheck_split box_000000100100 true check_0000001001000 check_0000001001001

private def box_000000100101 : RayRectangle := box_00000010010.half false true

private def pw107 := cornerPower qLo qHi (22607695/33554432:ℚ) (5347971266126,5347971266152) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (33093455/33554432:ℚ) (9783131522799,9783131522803) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (31918257/33554432:ℚ) (9238241605739,9238241605747) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (24704847/33554432:ℚ) (6155327220872,6155327220895) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw7,pw96,![pw107,pw108,pw109,pw110]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (-61/64:ℚ) (-15/16:ℚ) pw16.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-61/64:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap14Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-11/16:ℚ) pw106.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw106 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000000100101 : Fin 3 → ℚ := ![(7889/262144:ℚ), (465201/2097152:ℚ), (-791757/1048576:ℚ)]

private def mixed_000000100101 : ℚ := (249/16384:ℚ)

private def form_000000100101 : CornerBilinear := cornerBilinearOf 1 shift_000000100101 mixed_000000100101

private theorem check_000000100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000100101) (cross:=mixed_000000100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000100101) (ps:=profiles) box_000000100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt19 pt11 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw65,pw19,pw41,pw42] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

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

private def pw111 := cornerPower qLo qHi (21/32:ℚ) (5129342821721,5129342821747) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (21939581/33554432:ℚ) (5099648502567,5099648502593) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (33473917/33554432:ℚ) (9961994986348,9961994986351) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (32062083/33554432:ℚ) (9304307631883,9304307631891) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (23512445/33554432:ℚ) (5691139289757,5691139289781) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw80,pw111,![pw112,pw113,pw114,pw115]⟩

private def pw116 := cornerPower qLo qHi (2710343/4194304:ℚ) (5005351798436,5005351798463) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (4152135/4194304:ℚ) (9841119116251,9841119116255) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (3974329/4194304:ℚ) (9181593822513,9181593822521) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (2972487/4194304:ℚ) (5794084194157,5794084194181) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw7,pw111,![pw116,pw117,pw118,pw119]⟩

private def pw120 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def gap15Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-21/32:ℚ) pw120.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-21/32:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw120 (B:=(21/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000001001110 : Fin 3 → ℚ := ![(2151/65536:ℚ), (3823589/16777216:ℚ), (-391243/524288:ℚ)]

private def mixed_0000001001110 : ℚ := (157/8192:ℚ)

private def form_0000001001110 : CornerBilinear := cornerBilinearOf 1 shift_0000001001110 mixed_0000001001110

private theorem check_0000001001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000001001110) (cross:=mixed_0000001001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000001001110) (ps:=profiles) box_0000001001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt21 pt20 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw106,pw19,pw41,pw65] (by decide +kernel) (gx:=gap13Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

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

private def box_00000010110 : RayRectangle := box_0000001011.half true false

private theorem check_00000010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010110 :=
  adaptiveCornerCheck_omitted (r:=box_00000010110) (main:=1) ![⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4376936354876,4376936354903),
    (7596218781107,7596218781148),
    (7142184228789,7142184228836)⟩,⟨(4937128221282,4937128221309),
    (8031758343689,8031758343724),
    (7371682281898,7371682281942)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00000010111 : RayRectangle := box_0000001011.half true true

private theorem check_00000010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010111 :=
  adaptiveCornerCheck_omitted (r:=box_00000010111) (main:=1) ![⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3669518874201,3669518874229),
    (7142184228789,7142184228836),
    (6666666666663,6666666666715)⟩,⟨(4195786660534,4195786660562),
    (7596218781107,7596218781148),
    (6907329645557,6907329645606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0000001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001011 :=
  adaptiveCornerCheck_split box_0000001011 true check_00000010110 check_00000010111

private theorem check_000000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101 :=
  adaptiveCornerCheck_split box_000000101 false check_0000001010 check_0000001011

private theorem check_00000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010 :=
  adaptiveCornerCheck_split box_00000010 true check_000000100 check_000000101

private def box_00000011 : RayRectangle := box_0000001.half false true

private def box_000000110 : RayRectangle := box_00000011.half true false

private def pw121 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw122 := cornerPower qLo qHi (20759713/33554432:ℚ) (4671862728232,4671862728259) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (33342625/33554432:ℚ) (9900136645025,9900136645028) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (31669087/33554432:ℚ) (9124197964060,9124197964068) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (22856865/33554432:ℚ) (5441693608053,5441693608079) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw7,pw121,![pw122,pw123,pw124,pw125]⟩

private def pw126 := cornerPower qLo qHi (19733285/33554432:ℚ) (4311080155318,4311080155345) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (32316197/33554432:ℚ) (9421458198146,9421458198153) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (30598363/33554432:ℚ) (8640115714128,8640115714139) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (23927589/33554432:ℚ) (5851224331820,5851224331844) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw3,pw121,![pw126,pw127,pw128,pw129]⟩

private def pw130 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def gap16Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw130.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw130 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000000110 : Fin 3 → ℚ := ![(8627/262144:ℚ), (1904817/8388608:ℚ), (-1569023/2097152:ℚ)]

private def mixed_000000110 : ℚ := (309/16384:ℚ)

private def form_000000110 : CornerBilinear := cornerBilinearOf 1 shift_000000110 mixed_000000110

private theorem check_000000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000110) (cross:=mixed_000000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000110) (ps:=profiles) box_000000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt23 pt13 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw65,pw19,pw41,pw55] (by decide +kernel) (gx:=gap7Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_000000111 : RayRectangle := box_00000011.half true true

private def box_0000001110 : RayRectangle := box_000000111.half false false

private def box_00000011100 : RayRectangle := box_0000001110.half true false

private def box_000000111000 : RayRectangle := box_00000011100.half false false

private def box_0000001110000 : RayRectangle := box_000000111000.half true false

private def pw131 := cornerPower qLo qHi (19/32:ℚ) (4376936354876,4376936354903) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (4959677/8388608:ℚ) (4347641204424,4347641204451) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (8367549/8388608:ℚ) (9960239876412,9960239876415) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (7885379/8388608:ℚ) (9066012052867,9066012052876) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (5483965/8388608:ℚ) (5098277718553,5098277718579) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw7,pw131,![pw132,pw133,pw134,pw135]⟩

private def pw136 := cornerPower qLo qHi (59/64:ℚ) (8790356821163,8790356821174) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (5125769/8388608:ℚ) (4580655103585,4580655103613) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (8271497/8388608:ℚ) (9779633100262,9779633100266) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (7850359/8388608:ℚ) (9002279103997,9002279104006) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (5781129/8388608:ℚ) (5543035212163,5543035212188) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw136,pw121,![pw137,pw138,pw139,pw140]⟩

private def pw141 := cornerPower qLo qHi (4895571/8388608:ℚ) (4258911287850,4258911287877) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (8303443/8388608:ℚ) (9839565817911,9839565817915) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (7818413/8388608:ℚ) (8944285388751,8944285388761) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (5550931/8388608:ℚ) (5197303415924,5197303415949) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw136,pw131,![pw141,pw142,pw143,pw144]⟩

private def pw145 := cornerPower (2-qHi) (2-qLo) (64/59:ℚ) (10343378781811,10343378781823) (by decide +kernel)

private def gap17Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-59/64:ℚ) pw145.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-59/64:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw145 (B:=(59/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw146 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap18Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-19/32:ℚ) pw146.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-19/32:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw146 (B:=(19/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000001110000 : Fin 3 → ℚ := ![(9767/262144:ℚ), (3974209/16777216:ℚ), (-383937/524288:ℚ)]

private def mixed_0000001110000 : ℚ := (213/8192:ℚ)

private def form_0000001110000 : CornerBilinear := cornerBilinearOf 1 shift_0000001110000 mixed_0000001110000

private theorem check_0000001110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000001110000) (cross:=mixed_0000001110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000001110000) (ps:=profiles) box_0000001110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt25 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw130,pw19,pw41,pw90] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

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

private def pw147 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.1)

private def pw148 := cornerPower qLo qHi (4665917/8388608:ℚ) (3946628251954,3946628251982) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (8335933/8388608:ℚ) (9900657614443,9900657614447) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (7785923/8388608:ℚ) (8885446120358,8885446120368) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (5321277/8388608:ℚ) (4860646860971,4860646860998) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw136,pw147,![pw148,pw149,pw150,pw151]⟩

private def pw152 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (20246459/33554432:ℚ) (4490119902300,4490119902327) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (32829371/33554432:ℚ) (9659684415852,9659684415857) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (31133765/33554432:ℚ) (8880957574533,8880957574543) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (23392187/33554432:ℚ) (5645072943828,5645072943853) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw152,pw121,![pw153,pw154,pw155,pw156]⟩

private def pw157 := cornerPower qLo qHi (18407517/33554432:ℚ) (3861122745848,3861122745875) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (33087581/33554432:ℚ) (9780379410393,9780379410397) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (30875555/33554432:ℚ) (8764500940699,8764500940710) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (21553245/33554432:ℚ) (4958053464785,4958053464811) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw152,pw147,![pw157,pw158,pw159,pw160]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (-59/64:ℚ) (-29/32:ℚ) pw43.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-59/64:ℚ):ℝ) ((-29/32:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw161 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def gap20Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-9/16:ℚ) pw161.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-9/16:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw161 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000000111001 : Fin 3 → ℚ := ![(10187/262144:ℚ), (4020749/16777216:ℚ), (-381669/524288:ℚ)]

private def mixed_000000111001 : ℚ := (233/8192:ℚ)

private def form_000000111001 : CornerBilinear := cornerBilinearOf 1 shift_000000111001 mixed_000000111001

private theorem check_000000111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000111001) (cross:=mixed_000000111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000111001) (ps:=profiles) box_000000111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt28 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw130,pw19,pw16,pw90] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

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

private def pw162 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw163 := cornerPower qLo qHi (16577983/33554432:ℚ) (3270812383486,3270812383513) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (33355199/33554432:ℚ) (9906054737479,9906054737483) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (30607937/33554432:ℚ) (8644400938063,8644400938074) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (19723711/33554432:ℚ) (4307765506763,4307765506790) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw152,pw162,![pw163,pw164,pw165,pw166]⟩

private def pw167 := cornerPower qLo qHi (502095/1048576:ℚ) (3112481482554,3112481482582) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (1026383/1048576:ℚ) (9666627074173,9666627074178) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (939697/1048576:ℚ) (8404979332176,8404979332189) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (633167/1048576:ℚ) (4495353135128,4495353135155) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw3,pw162,![pw167,pw168,pw169,pw170]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw18.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw171 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap22Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw171.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw171 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000001111 : Fin 3 → ℚ := ![(22269/524288:ℚ), (515343/2097152:ℚ), (-1506625/2097152:ℚ)]

private def mixed_0000001111 : ℚ := (2231/65536:ℚ)

private def form_0000001111 : CornerBilinear := cornerBilinearOf 1 shift_0000001111 mixed_0000001111

private theorem check_0000001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000001111) (cross:=mixed_0000001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000001111) (ps:=profiles) box_0000001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt31 pt24 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw130,pw19,pw16,pw90] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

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

private def pw172 := cornerPower qLo qHi (28853177/33554432:ℚ) (7872194203947,7872194203963) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (29867079/33554432:ℚ) (8315125865801,8315125865814) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (37241785/33554432:ℚ) (11796904079508,11796904079525) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw56,pw0,![pw172,pw172,pw173,pw174]⟩

private def pw175 := cornerPower qLo qHi (10688325/16777216:ℚ) (4893821272418,4893821272445) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (14882629/16777216:ℚ) (8270241099668,8270241099682) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (14477499/16777216:ℚ) (7916270624219,7916270624234) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw56,pw56,![pw175,pw176,pw177,pw176]⟩

private def pw178 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.1)

private def shift_0000010 : Fin 3 → ℚ := ![(50303/2097152:ℚ), (3443191/16777216:ℚ), (-3261085/4194304:ℚ)]

private def mixed_0000010 : ℚ := (3523/524288:ℚ)

private def form_0000010 : CornerBilinear := cornerBilinearOf 1 shift_0000010 mixed_0000010

private theorem check_0000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000010) (cross:=mixed_0000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000010) (ps:=profiles) box_0000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt13 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw41,pw41,pw178] (by decide +kernel) (gx:=gap6Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_0000011 : RayRectangle := box_000001.half true true

private def pw179 := cornerPower qLo qHi (7012693/16777216:ℚ) (2509346425520,2509346425547) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (15401301/16777216:ℚ) (8731700911264,8731700911275) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (13958827/16777216:ℚ) (7471494926510,7471494926528) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (11206997/16777216:ℚ) (5275528896539,5275528896565) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw56,pw162,![pw179,pw180,pw181,pw182]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw171.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw171 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000011 : Fin 3 → ℚ := ![(43513/1048576:ℚ), (2019659/8388608:ℚ), (-382797/524288:ℚ)]

private def mixed_0000011 : ℚ := (3941/131072:ℚ)

private def form_0000011 : CornerBilinear := cornerBilinearOf 1 shift_0000011 mixed_0000011

private theorem check_0000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000011) (cross:=mixed_0000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000011) (ps:=profiles) box_0000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt32 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw19,pw16,pw43] (by decide +kernel) (gx:=gap6Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000001 :=
  adaptiveCornerCheck_split box_000001 true check_0000010 check_0000011

private theorem check_00000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000 :=
  adaptiveCornerCheck_split box_00000 false check_000000 check_000001

private def box_00001 : RayRectangle := box_0000.half false true

private def pw183 := cornerPower qLo qHi (24153925/33554432:ℚ) (5939191123245,5939191123269) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (26177723/33554432:ℚ) (6747027426190,6747027426211) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (40931141/33554432:ℚ) (13702144389948,13702144389980) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw162,pw0,![pw183,pw183,pw184,pw185]⟩

private def pw186 := cornerPower qLo qHi (311141/1048576:ℚ) (1457827552911,1457827552933) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (835429/1048576:ℚ) (6975566283351,6975566283371) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (737435/1048576:ℚ) (5723965505098,5723965505123) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw162,pw162,![pw186,pw187,pw188,pw187]⟩

private def pw189 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def gap24Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw171.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw171 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw190 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def shift_00001 : Fin 3 → ℚ := ![(23619/131072:ℚ), (5659323/16777216:ℚ), (-4548049/8388608:ℚ)]

private def mixed_00001 : ℚ := (315189/1048576:ℚ)

private def form_00001 : CornerBilinear := cornerBilinearOf 1 shift_00001 mixed_00001

private theorem check_00001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00001) (cross:=mixed_00001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00001) (ps:=profiles) box_00001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt35 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw16,pw43,pw190] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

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

private def pw191 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw192 := cornerPower qLo qHi (1555705/4194304:ℚ) (2076370694447,2076370694471) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (4177145/4194304:ℚ) (9935236426964,9935236426968) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (3687175/4194304:ℚ) (8152592676049,8152592676063) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (2079993/4194304:ℚ) (3290209429833,3290209429861) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw3,pw191,![pw192,pw193,pw194,pw195]⟩

private def pw196 := cornerPower qLo qHi (7522879/16777216:ℚ) (2804792830610,2804792830637) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (15911487/16777216:ℚ) (9194569407890,9194569407898) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (14497217/16777216:ℚ) (7933366126996,7933366127012) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (10668607/16777216:ℚ) (4879519632148,4879519632174) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw26,pw162,![pw196,pw197,pw198,pw199]⟩

private def pw200 := cornerPower qLo qHi (11432659/33554432:ℚ) (1814961211425,1814961211449) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (32404179/33554432:ℚ) (9462145253262,9462145253269) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (28413229/33554432:ℚ) (7682795406488,7682795406505) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (17724115/33554432:ℚ) (3636399944155,3636399944183) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw26,pw191,![pw200,pw201,pw202,pw203]⟩

private def pw204 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap25Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw204.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw204 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000100100 : Fin 3 → ℚ := ![(30249/524288:ℚ), (1131391/4194304:ℚ), (-704017/1048576:ℚ)]

private def mixed_000100100 : ℚ := (8301/131072:ℚ)

private def form_000100100 : CornerBilinear := cornerBilinearOf 1 shift_000100100 mixed_000100100

private theorem check_000100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100100) (cross:=mixed_000100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100100) (ps:=profiles) box_000100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt38 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw171,pw19,pw43,pw120] (by decide +kernel) (gx:=gap3Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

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

private def pw205 := cornerPower qLo qHi (1972027/8388608:ℚ) (1007887281209,1007887281227) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (8263483/8388608:ℚ) (9764619540667,9764619540671) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (6940869/8388608:ℚ) (7406201812387,7406201812405) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (3544891/8388608:ℚ) (2553207491840,2553207491866) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw26,pw189,![pw205,pw206,pw207,pw208]⟩

private def pw209 := cornerPower qLo qHi (3447251/16777216:ℚ) (814215363045,814215363062) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (16030163/16777216:ℚ) (9303499511392,9303499511400) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (13329965/16777216:ℚ) (6945071004573,6945071004593) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (7641555/16777216:ℚ) (2875244858296,2875244858323) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw56,pw189,![pw209,pw210,pw211,pw212]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw65.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw65 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw213 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap27Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw213.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw213 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw214 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def shift_00010011 : Fin 3 → ℚ := ![(10217/131072:ℚ), (2469377/8388608:ℚ), (-653847/1048576:ℚ)]

private def mixed_00010011 : ℚ := (13383/131072:ℚ)

private def form_00010011 : CornerBilinear := cornerBilinearOf 1 shift_00010011 mixed_00010011

private theorem check_00010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010011) (cross:=mixed_00010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010011) (ps:=profiles) box_00010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt41 pt35 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw214,pw19,pw18,pw106] (by decide +kernel) (gx:=gap26Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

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

private def pw215 := cornerPower qLo qHi (749515/8388608:ℚ) (217529250027,217529250035) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (7040971/8388608:ℚ) (7576209243933,7576209243951) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (5541941/8388608:ℚ) (5183968658766,5183968658792) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (4943819/8388608:ℚ) (4325629118688,4325629118715) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw162,pw189,![pw215,pw216,pw217,pw218]⟩

private def pw219 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def shift_000110 : Fin 3 → ℚ := ![(235147/2097152:ℚ), (1342201/4194304:ℚ), (-604821/1048576:ℚ)]

private def mixed_000110 : ℚ := (10777/65536:ℚ)

private def form_000110 : CornerBilinear := cornerBilinearOf 1 shift_000110 mixed_000110

private theorem check_000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000110) (cross:=mixed_000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000110) (ps:=profiles) box_000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt42 pt37 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw219,pw41,pw55,pw42] (by decide +kernel) (gx:=gap23Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_000111 : RayRectangle := box_00011.half true true

private def box_0001110 : RayRectangle := box_000111.half false false

private def box_00011100 : RayRectangle := box_0001110.half true false

private def pw220 := cornerPower qLo qHi (3497737/33554432:ℚ) (277731972911,277731972921) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (32857865/33554432:ℚ) (9672976191713,9672976191718) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (25862391/33554432:ℚ) (6618666666890,6618666666912) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (11886345/33554432:ℚ) (1930433867228,1930433867253) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw56,pw73,![pw220,pw221,pw222,pw223]⟩

private def pw224 := cornerPower qLo qHi (2463007/16777216:ℚ) (477884847623,477884847635) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (15045919/16777216:ℚ) (8414521201768,8414521201781) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (12217057/16777216:ℚ) (6048757753311,6048757753335) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (8754463/16777216:ℚ) (3566673326816,3566673326844) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw121,pw189,![pw224,pw225,pw226,pw227]⟩

private def pw228 := cornerPower qLo qHi (1647497/33554432:ℚ) (84217539317,84217539323) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (31007625/33554432:ℚ) (8823995639231,8823995639241) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (23518327/33554432:ℚ) (5693396007318,5693396007343) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (14230409/33554432:ℚ) (2567733473461,2567733473488) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw121,pw73,![pw228,pw229,pw230,pw231]⟩

private def pw232 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap28Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw232.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw232 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw233 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw234 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_00011100 : Fin 3 → ℚ := ![(45645/262144:ℚ), (1621559/4194304:ℚ), (-590125/2097152:ℚ)]

private def mixed_00011100 : ℚ := (14781/32768:ℚ)

private def form_00011100 : CornerBilinear := cornerBilinearOf 1 shift_00011100 mixed_00011100

private theorem check_00011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011100) (cross:=mixed_00011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011100) (ps:=profiles) box_00011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt44 pt45 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw233,pw19,pw42,pw234] (by decide +kernel) (gx:=gap16Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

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

private def pw235 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw236 := cornerPower qLo qHi (846567/33554432:ℚ) (29314977510,29314977514) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (32707865/33554432:ℚ) (9603080501338,9603080501344) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (21818087/33554432:ℚ) (5054961501059,5054961501086) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (11736345/33554432:ℚ) (1891965115809,1891965115833) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw121,pw235,![pw236,pw237,pw238,pw239]⟩

private def pw240 := cornerPower qLo qHi (2693837/33554432:ℚ) (183597189986,183597189994) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (30860595/33554432:ℚ) (8757771151672,8757771151683) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (19471053/33554432:ℚ) (4220632568546,4220632568574) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (14083379/33554432:ℚ) (2525811548216,2525811548242) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw162,pw235,![pw240,pw241,pw242,pw243]⟩

private def gap29Cap : ℚ := 4*(pw73.cert.values.hi)

private theorem gap29 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_uniform pw73 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw244 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def shift_0001111 : Fin 3 → ℚ := ![(124941/1048576:ℚ), (6694299/16777216:ℚ), (-1174857/4194304:ℚ)]

private def mixed_0001111 : ℚ := (20171/131072:ℚ)

private def form_0001111 : CornerBilinear := cornerBilinearOf 1 shift_0001111 mixed_0001111

private theorem check_0001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001111) (cross:=mixed_0001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001111) (ps:=profiles) box_0001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt47 pt43 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw244,pw19,pw65,pw146] (by decide +kernel) (gx:=gap22Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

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

private def pw245 := cornerPower qLo qHi (2901133/33554432:ℚ) (206488561316,206488561325) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (36455565/33554432:ℚ) (11404618112249,11404618112262) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (30653299/33554432:ℚ) (8664715160417,8664715160429) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw0,pw235,![pw245,pw246,pw247,pw245]⟩

private def pw248 := cornerPower qLo qHi (75419/33554432:ℚ) (634735442,634735445) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (37824155/33554432:ℚ) (12090623789428,12090623789447) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (29284709/33554432:ℚ) (8059618502354,8059618502368) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw0,pw73,![pw248,pw249,pw250,pw248]⟩

private def pw251 := cornerPower qLo qHi (9249/262144:ℚ) (49880283682,49880283687) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (271393/262144:ℚ) (10564951464201,10564951464208) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (220127/262144:ℚ) (7581484871260,7581484871277) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (42017/262144:ℚ) (549253368963,549253368977) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw3,pw235,![pw251,pw252,pw253,pw254]⟩

private def pw255 := cornerPower qLo qHi (1213377/33554432:ℚ) (51864926136,51864926141) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (36535359/33554432:ℚ) (11444207975070,11444207975083) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (26379201/33554432:ℚ) (6829517697843,6829517697863) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (2980927/33554432:ℚ) (215562257691,215562257699) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw3,pw73,![pw255,pw256,pw257,pw258]⟩

private def gap30Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap30 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw259 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (HlawkaLower.criticalCornerPowers.2.1.2.1)

private def pw260 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw261 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def shift_00100000 : Fin 3 → ℚ := ![(379891/2097152:ℚ), (5940261/16777216:ℚ), (1349579/1048576:ℚ)]

private def mixed_00100000 : ℚ := (428465/262144:ℚ)

private def form_00100000 : CornerBilinear := cornerBilinearOf 1 shift_00100000 mixed_00100000

private theorem check_00100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100000) (cross:=mixed_00100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100000) (ps:=profiles) box_00100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt50 pt51 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw259,pw260,pw16,pw261] (by decide +kernel) (gx:=gap1Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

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

private def pw262 := cornerPower qLo qHi (2515371/33554432:ℚ) (164695928369,164695928376) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (39427669/33554432:ℚ) (12913041344149,12913041344175) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (27681195/33554432:ℚ) (7371443115428,7371443115446) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw0,pw189,![pw262,pw263,pw264,pw262]⟩

private def pw265 := cornerPower qLo qHi (1501351/16777216:ℚ) (218063319872,218063319881) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (17373017/16777216:ℚ) (10568677831361,10568677831367) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (11987111/16777216:ℚ) (5869308876395,5869308876419) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (2692953/16777216:ℚ) (550505122130,550505122144) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw56,pw73,![pw265,pw266,pw267,pw268]⟩

private def pw269 := cornerPower qLo qHi (1594213/8388608:ℚ) (719473014326,719473014342) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (8891547/8388608:ℚ) (10966792476597,10966792476607) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (5788517/8388608:ℚ) (5554266850889,5554266850914) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (502939/8388608:ℚ) (115584370302,115584370308) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw56,pw189,![pw269,pw270,pw271,pw272]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw232.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw232 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw273 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.1)

private def shift_0010001 : Fin 3 → ℚ := ![(1899543/4194304:ℚ), (10264381/16777216:ℚ), (-1813539/1048576:ℚ)]

private def mixed_0010001 : ℚ := (-765/512:ℚ)

private def form_0010001 : CornerBilinear := cornerBilinearOf 1 shift_0010001 mixed_0010001

private theorem check_0010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010001) (cross:=mixed_0010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010001) (ps:=profiles) box_0010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt53 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw233,pw273,pw18,pw261] (by decide +kernel) (gx:=gap8Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private theorem check_001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 true check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half true true

private def pw274 := cornerPower qLo qHi (4642705/16777216:ℚ) (1305184970235,1305184970256) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (20523119/16777216:ℚ) (13763263156739,13763263156772) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (13031313/16777216:ℚ) (6700069985984,6700069986006) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw0,pw162,![pw274,pw275,pw276,pw274]⟩

private def pw277 := cornerPower qLo qHi (13504633/33554432:ℚ) (2363286969639,2363286969665) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (36827015/33554432:ℚ) (11589343583441,11589343583455) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (21893241/33554432:ℚ) (5082586952695,5082586952721) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (5116025/33554432:ℚ) (507429036180,507429036193) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw56,pw162,![pw277,pw278,pw279,pw280]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw213.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw213 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw281 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw282 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_001001 : Fin 3 → ℚ := ![(690565/4194304:ℚ), (219279/524288:ℚ), (-4006703/4194304:ℚ)]

private def mixed_001001 : ℚ := (-178871/524288:ℚ)

private def form_001001 : CornerBilinear := cornerBilinearOf 1 shift_001001 mixed_001001

private theorem check_001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001) (cross:=mixed_001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001) (ps:=profiles) box_001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt56 pt55 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw281,pw190,pw55,pw282] (by decide +kernel) (gx:=gap8Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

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

private def pw283 := cornerPower qLo qHi (2981661/4194304:ℚ) (5822452555674,5822452555698) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (5406947/4194304:ℚ) (14955778129069,14955778129112) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw283,pw284,pw283,pw283]⟩

private def pw285 := cornerPower qLo qHi (28470445/33554432:ℚ) (7707330674238,7707330674255) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (38638419/33554432:ℚ) (12505751378092,12505751378114) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (20081837/33554432:ℚ) (4432392699298,4432392699326) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw56,pw0,![pw285,pw286,pw287,pw287]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw171.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw171 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw288 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.1)

private def shift_00110 : Fin 3 → ℚ := ![(373015/4194304:ℚ), (26463/65536:ℚ), (-3885503/4194304:ℚ)]

private def mixed_00110 : ℚ := (-198967/1048576:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 1 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt58 pt57 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw288,pw54,pw90] (by decide +kernel) (gx:=gap8Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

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

private def pw289 := cornerPower qLo qHi (20042107/33554432:ℚ) (4418502102499,4418502102527) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (21900933/33554432:ℚ) (5085417547143,5085417547169) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (45207931/33554432:ℚ) (16039719081183,16039719081237) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw189,pw0,![pw289,pw289,pw290,pw291]⟩

private def pw292 := cornerPower qLo qHi (5504377/33554432:ℚ) (569820818372,569820818386) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (22281593/33554432:ℚ) (5226222255959,5226222255985) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (19661447/33554432:ℚ) (4286231835197,4286231835225) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (30670201/33554432:ℚ) (8672288792198,8672288792209) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw189,pw162,![pw292,pw293,pw294,pw295]⟩

private def pw296 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_01000 : Fin 3 → ℚ := ![(-149537/1048576:ℚ), (2951411/16777216:ℚ), (-6489439/8388608:ℚ)]

private def mixed_01000 : ℚ := (-340317/2097152:ℚ)

private def form_01000 : CornerBilinear := cornerBilinearOf 1 shift_01000 mixed_01000

private theorem check_01000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01000) (cross:=mixed_01000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01000) (ps:=profiles) box_01000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt37 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw65,pw42,pw54,pw296] (by decide +kernel) (gx:=gap27Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_01001 : RayRectangle := box_0100.half true true

private def pw297 := cornerPower qLo qHi (107011/524288:ℚ) (805659643858,805659643875) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (417277/524288:ℚ) (6963990140206,6963990140226) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (238083/524288:ℚ) (2861600672224,2861600672251) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (286205/524288:ℚ) (3831112694415,3831112694443) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw189,pw235,![pw297,pw298,pw299,pw300]⟩

private def gap34Cap : ℚ := 4*(pw189.cert.values.hi)

private theorem gap34 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_uniform pw189 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw301 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def shift_01001 : Fin 3 → ℚ := ![(39437/4194304:ℚ), (5773645/16777216:ℚ), (-3667205/8388608:ℚ)]

private def mixed_01001 : ℚ := (74317/524288:ℚ)

private def form_01001 : CornerBilinear := cornerBilinearOf 1 shift_01001 mixed_01001

private theorem check_01001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01001) (cross:=mixed_01001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01001) (ps:=profiles) box_01001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt48 pt61 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw301,pw16,pw90,pw16] (by decide +kernel) (gx:=gap27Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private theorem check_0100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_split box_0100 true check_01000 check_01001

private def box_0101 : RayRectangle := box_010.half false true

private def pw302 := cornerPower qLo qHi (15942287/33554432:ℚ) (3074264848745,3074264848773) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (17612145/33554432:ℚ) (3600056686441,3600056686469) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (49496719/33554432:ℚ) (18517557569295,18517557569374) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw235,pw0,![pw302,pw302,pw303,pw304]⟩

private def pw305 := cornerPower qLo qHi (11325925/33554432:ℚ) (1788178604974,1788178604997) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (22228507/33554432:ℚ) (5206500853588,5206500853614) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw235,pw235,![pw305,pw306,pw305,pw306]⟩

private def gap35Cap : ℚ := 4*(pw162.cert.values.hi)

private theorem gap35 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_uniform pw162 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw307 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (HlawkaLower.criticalCornerPowers.2.2.2.2.2.1.2.2.2.2.1)

private def shift_0101 : Fin 3 → ℚ := ![(-282917/4194304:ℚ), (5451291/16777216:ℚ), (-2622749/4194304:ℚ)]

private def mixed_0101 : ℚ := (-377401/4194304:ℚ)

private def form_0101 : CornerBilinear := cornerBilinearOf 1 shift_0101 mixed_0101

private theorem check_0101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101) (cross:=mixed_0101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101) (ps:=profiles) box_0101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt62 pt63 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw130,pw42,pw120,pw307] (by decide +kernel) (gx:=gap29Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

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

private def pw308 := cornerPower qLo qHi (2359917/16777216:ℚ) (446572754167,446572754179) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (14417299/16777216:ℚ) (7864161501521,7864161501536) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (8651373/16777216:ℚ) (3500334386400,3500334386428) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (8125843/16777216:ℚ) (3169364787578,3169364787605) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw191,pw235,![pw308,pw309,pw310,pw311]⟩

private def pw312 := cornerPower qLo qHi (11879727/33554432:ℚ) (1928730604603,1928730604627) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (30063313/33554432:ℚ) (8401882429256,8401882429269) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (16074031/33554432:ℚ) (3114628247315,3114628247343) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (9091793/33554432:ℚ) (1262313443319,1262313443340) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw191,pw189,![pw312,pw313,pw314,pw315]⟩

private def pw316 := cornerPower qLo qHi (14157407/33554432:ℚ) (2546886945677,2546886945703) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (27785633/33554432:ℚ) (7415572101729,7415572101747) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (11008417/33554432:ℚ) (1709379514668,1709379514691) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw189,pw189,![pw316,pw317,pw316,pw318]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw213.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw213 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap37Cap : ℚ := 4*(pw73.cert.values.hi)

private theorem gap37 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_uniform pw73 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0110001 : Fin 3 → ℚ := ![(-15859/1048576:ℚ), (1417693/4194304:ℚ), (-3412019/4194304:ℚ)]

private def mixed_0110001 : ℚ := (-74405/262144:ℚ)

private def form_0110001 : CornerBilinear := cornerBilinearOf 1 shift_0110001 mixed_0110001

private theorem check_0110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110001) (cross:=mixed_0110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110001) (ps:=profiles) box_0110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt66 pt62 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw219,pw43,pw234,pw161] (by decide +kernel) (gx:=gap36Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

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

private def pw319 := cornerPower qLo qHi (10836939/16777216:ℚ) (5002108289208,5002108289234) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (14328885/16777216:ℚ) (7787860854900,7787860854916) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (6642635/16777216:ℚ) (2302732927726,2302732927752) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (1745973/16777216:ℚ) (277003521010,277003521020) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw189,pw162,![pw319,pw320,pw321,pw322]⟩

private def pw323 := cornerPower qLo qHi (26524775/33554432:ℚ) (6889349362288,6889349362308) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (23806873/33554432:ℚ) (5804505725725,5804505725749) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (9747559/33554432:ℚ) (1409634471306,1409634471328) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (7029657/33554432:ℚ) (839658097730,839658097747) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw235,pw162,![pw323,pw324,pw325,pw326]⟩

private def gap38Cap : ℚ := 4*(pw189.cert.values.hi)

private theorem gap38 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_uniform pw189 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01110 : Fin 3 → ℚ := ![(-282917/4194304:ℚ), (5451291/16777216:ℚ), (-3405121/4194304:ℚ)]

private def mixed_01110 : ℚ := (-93419/524288:ℚ)

private def form_01110 : CornerBilinear := cornerBilinearOf 1 shift_01110 mixed_01110

private theorem check_01110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01110) (cross:=mixed_01110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01110) (ps:=profiles) box_01110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt68 pt64 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw18,pw214,pw106] (by decide +kernel) (gx:=gap29Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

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

private def pw327 := cornerPower qLo qHi (21044663/16777216:ℚ) (14321724178541,14321724178579) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (12509769/16777216:ℚ) (6280061114208,6280061114231) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (4267447/16777216:ℚ) (1141978048554,1141978048573) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw235,pw0,![pw327,pw328,pw329,pw329]⟩

private def pw330 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw331 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt71 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw330,pw330,pw330,pw331]⟩

private def pw332 := cornerPower qLo qHi (65507159/33554432:ℚ) (28873086969316,28873086969525) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (1601705/33554432:ℚ) (80537709996,80537710002) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw332,pw333,pw333,pw333]⟩

private def gap39Cap : ℚ := 4*(pw162.cert.values.hi)

private theorem gap39 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_uniform pw162 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap40Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap40 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw334 := cornerPower (2-qHi) (2-qLo) (32/63:ℚ) (7549181744902,7549181744960) (by decide +kernel)

private def pw335 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(-5831693/33554432:ℚ), (7407393/33554432:ℚ), (-24477181/33554432:ℚ)]

private def mixed_1 : ℚ := (-7449541/33554432:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 1 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt70 pt71 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw334,pw65,pw234,pw335] (by decide +kernel) (gx:=gap39Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 1 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)], ![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(289/3168:ℚ), (437/1056:ℚ), (49/99:ℚ), (0:ℚ)], ![(289/3200:ℚ), (1311/3200:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(3967933759/8388608000:ℚ), (349043471/838860800:ℚ), (930239531/8388608000:ℚ)], ![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)], ![(203036637/419430400:ℚ), (3397635729/8388608000:ℚ), (930239531/8388608000:ℚ)], ![(49/99:ℚ), (437/1056:ℚ), (289/3168:ℚ)], ![(812058643/1677721600:ℚ), (349076939/838860800:ℚ), (167509079/1677721600:ℚ)]]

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


end HlawkaExplicitHighZeroBox10011010Ray1
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(223/1584:ℚ), (3241/7920:ℚ), (9/20:ℚ), (0:ℚ)], ![(223/1600:ℚ), (3241/8000:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (421/990:ℚ), (9/20:ℚ), (0:ℚ)], ![(247/2000:ℚ), (421/1000:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (3241/7920:ℚ), (3691/7920:ℚ), (0:ℚ)], ![(247/2000:ℚ), (3241/8000:ℚ), (3691/8000:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(9/20:ℚ), (3241/7920:ℚ), (223/1584:ℚ)], ![(92687343880297/209088000000000:ℚ), (3753241301741497/9199872000000000:ℚ), (91225837835029/613324800000000:ℚ)], ![(9/20:ℚ), (421/990:ℚ), (247/1980:ℚ)], ![(5804421346729/13068000000000:ℚ), (10131432360953/23958000000000:ℚ), (19110771020263/143748000000000:ℚ)], ![(3691/7920:ℚ), (3241/7920:ℚ), (247/1980:ℚ)], ![(468045949639619/1022208000000000:ℚ), (418093328169569/1022208000000000:ℚ), (34017180547703/255552000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)], ![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(289/3168:ℚ), (437/1056:ℚ), (49/99:ℚ), (0:ℚ)], ![(289/3200:ℚ), (1311/3200:ℚ), (49/100:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(3967933759/8388608000:ℚ), (349043471/838860800:ℚ), (930239531/8388608000:ℚ)], ![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)], ![(203036637/419430400:ℚ), (3397635729/8388608000:ℚ), (930239531/8388608000:ℚ)], ![(49/99:ℚ), (437/1056:ℚ), (289/3168:ℚ)], ![(812058643/1677721600:ℚ), (349076939/838860800:ℚ), (167509079/1677721600:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  refine ⟨?_,?_⟩
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox11101Ray1.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox10011010Ray1.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj

#print axioms solution

