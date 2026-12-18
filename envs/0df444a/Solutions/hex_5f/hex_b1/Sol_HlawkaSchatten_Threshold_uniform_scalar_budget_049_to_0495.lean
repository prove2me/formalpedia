-- Prove2me | solution 1 for HlawkaSchatten.Threshold.uniform_scalar_budget_049_to_0495
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-17T21:26:06.986501+00:00
-- url     : https://prove2.me/submissions/86e88ebd-a709-437c-a625-1d7a0f9d0942

import Definitions.hex_86.hex_cc.Def_HlawkaCombinedRay36
import Definitions.hex_be.hex_f5.Def_HlawkaCombinedRay37
import Definitions.hex_ed.hex_c5.Def_HlawkaCombinedRay38
import Definitions.hex_05.hex_3b.Def_HlawkaCombinedRay39

section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open scoped BigOperators

set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option maxHeartbeats 25000000

section
open HlawkaSchatten.Threshold HlawkaCommonPower0
set_option maxRecDepth 12000
set_option maxHeartbeats 25000000
set_option linter.unusedVariables false
namespace HlawkaCommonEdge1Chart1Piece111111
private def qLo : ℚ := (11/7:ℚ)
private def qHi : ℚ := (301994/190537:ℚ)
private def cp (x : ℚ) (a b : ℕ) (h : (powerIntervalFromScaled x (a,b)).LinearValid x qLo qHi := by decide +kernel) := cornerPowerLinear qLo qHi x (a,b) h
private def cm (x : ℚ) (a : ℕ) (h : (powerIntervalFromScaled x (a,a+3)).LinearValid x qLo qLo := by decide +kernel) := cornerPowerLinear qLo qLo x (a,a+3) h
private def cc (x : ℚ) (a b : ℕ) (h : (powerIntervalFromScaled x (a,b)).LinearValid x qLo qLo := by decide +kernel) := cornerPowerLinear qLo qLo x (a,b) h
private def ci (x : ℚ) (a b : ℕ) (h : (powerIntervalFromScaled x (a,b)).LinearValid x (2-qHi) (2-qLo) := by decide +kernel) := cornerPowerLinear (2-qHi) (2-qLo) x (a,b) h
variable {q : ℝ} [qRange : Fact ((qLo:ℝ) ≤ q ∧ q ≤ (qHi:ℝ))]
private def rayProfiles : List RayProfile := [
  ⟨![(49/100:ℚ), (17/100:ℚ), (17/100:ℚ), (17/100:ℚ)],![(3355447011/10000000000:ℚ), (1635076733/5000000000:ℚ), (3374399523/10000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (61/240:ℚ), (61/240:ℚ), (1/600:ℚ)],![(511148857/2000000000:ℚ), (1276497479/5000000000:ℚ), (4891260757/10000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (221/500:ℚ), (17/500:ℚ), (17/500:ℚ)],![(676231427/10000000000:ℚ), (4700113057/10000000000:ℚ), (1155913879/2500000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (221/500:ℚ), (199/3000:ℚ), (1/600:ℚ)],![(169908491/2500000000:ℚ), (4432467417/10000000000:ℚ), (4887898619/10000000000:ℚ)]⟩,
  ⟨![(99/200:ℚ), (101/600:ℚ), (101/600:ℚ), (101/600:ℚ)],![(332252573/1000000000:ℚ), (413991801/1250000000:ℚ), (1682769931/5000000000:ℚ)]⟩,
  ⟨![(99/200:ℚ), (151/600:ℚ), (151/600:ℚ), (1/600:ℚ)],![(1265670457/5000000000:ℚ), (1266248961/5000000000:ℚ), (1234040291/2500000000:ℚ)]⟩,
  ⟨![(99/200:ℚ), (221/500:ℚ), (63/2000:ℚ), (63/2000:ℚ)],![(313487981/5000000000:ℚ), (4686930403/10000000000:ℚ), (937218727/2000000000:ℚ)]⟩,
  ⟨![(99/200:ℚ), (221/500:ℚ), (23/375:ℚ), (1/600:ℚ)],![(15742863/250000000:ℚ), (2217532721/5000000000:ℚ), (2467610019/5000000000:ℚ)]⟩
]
private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 1 p.weights p.coefficients)
private theorem hp : profiles.Forall (fun p => p.Nonneg) := by decide +kernel
private theorem qloPos : 0 < qLo := by norm_num [qLo]
private theorem qhiTwo : qHi < 2 := by norm_num [qHi]
private theorem qBounds : (qLo:ℝ) ≤ q ∧ q ≤ (qHi:ℝ) :=
  qRange.out
private theorem qOne : 1 < q :=
  (show (1:ℝ) < (qLo:ℝ) by norm_num [qLo]).trans_le qBounds.1
private theorem qTwo : q ≤ 2 :=
  qBounds.2.trans (by norm_num [qHi])
private theorem qloOne : 1 ≤ qLo := by norm_num [qLo]
private def b111111 : RayRectangle := ⟨⟨(3/4:ℚ),(1:ℚ)⟩,⟨(3/4:ℚ),(1:ℚ)⟩⟩
private def p0 : CornerPoint qLo qHi := ⟨u0p283,u0p283,![u0p274,u0p279,u0p229,u0p279]⟩
private def e0 := CompactRay.narrowSlope p0 u0p62 u0p62
private def p1 : CornerPoint qLo qHi := ⟨u0p283,u0p415,![(cp (29797703/33554432) 8284533780813 8297857620873),(cp (33116857/33554432) 9794098768025 9795838878583),(cp (24728249/33554432) 6164571248504 6190088911501),(cp (28922553/33554432) 7902215927307 7918118747388)]⟩
private def e1 := CompactRay.narrowSlope p1 u0p62 u0p100
private def p2 : CornerPoint qLo qHi := ⟨u0p145,u0p283,![(cp (14805547/16777216) 8202453287784 8216343669192),(cp (14554581/16777216) 7983178052332 7998547574898),(cp (11408853/16777216) 5426924635581 5455322437729),(cp (15603157/16777216) 8913780279714 8922536719224)]⟩
private def e2 := CompactRay.narrowSlope p2 u0p12 u0p62
private def p3 : CornerPoint qLo qHi := ⟨u0p145,u0p415,![(cp (15376039/16777216) 8709011683331 8719297109617),(cp (16081241/16777216) 9350528501351 9355891726278),(cp (12935513/16777216) 6622169549444 6645516903485),(cp (15032665/16777216) 8402775885264 8415271482169)]⟩
private def e3 := CompactRay.narrowSlope p3 u0p12 u0p100
private def g0c : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) u0p513.cert.values.hi
private theorem g0 : MomentBlendGap q ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (g0c:ℝ) :=
  momentBlendGap_rational_separated u0p513 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def g1c : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) u0p513.cert.values.hi
private theorem g1 : MomentBlendGap q ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (g1c:ℝ) :=
  momentBlendGap_rational_separated u0p513 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def v43 := cp (1904107/2097152) 8580823245643 8592045132439
private def p4 : CornerPoint qLo qHi := ⟨u0p145,u0p145,![(cp (1896981/2097152) 8529980788238 8541569613942),v43,(cp (1510891/2097152) 5947116578393 5973565632604),v43]⟩
private def e4 := CompactRay.narrowSlope p4 u0p12 u0p12
private def p5 : CornerPoint qLo qHi := ⟨u0p415,u0p283,![(cp (1896335/2097152) 8525377233402 8536999157157),(cp (1773681/2097152) 7668086652609 7685491822141),(cp (1511537/2097152) 5951147265914 5977579663545),(cp (2035825/2097152) 9540489989027 9544322932497)]⟩
private def e5 := CompactRay.narrowSlope p5 u0p100 u0p62
private def p6 : CornerPoint qLo qHi := ⟨u0p415,u0p145,![(cp (31084317/33554432) 8858611870627 8867784209281),(cp (29733091/33554432) 8256079876881 8269600897773),(cp (25538787/33554432) 6487887176581 6511900127642),(cp (31830243/33554432) 9197898404130 9204467523351)]⟩
private def e6 := CompactRay.narrowSlope p6 u0p100 u0p12
private def g2c : ℚ := cornerBlendUpper qHi (13/16:ℚ) (7/8:ℚ) u0p465.cert.values.hi
private theorem g2 : MomentBlendGap q ((13/16:ℚ):ℝ) ((7/8:ℚ):ℝ) (g2c:ℝ) :=
  momentBlendGap_rational_separated u0p465 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def v66 := cp (31095041/33554432) 8863456314849 8872592248947
private def p7 : CornerPoint qLo qHi := ⟨u0p415,u0p415,![(cp (31819519/33554432) 9192987271631 9199594838130),v66,(cp (26900737/33554432) 7044760681083 7065864552180),v66]⟩
private def e7 := CompactRay.narrowSlope p7 u0p100 u0p100
private def p8 : CornerPoint qLo qHi := ⟨u0p217,u0p283,![u0p296,u0p266,u0p266,u0p341]⟩
private def e8 := CompactRay.plain p8
private def v76 := cp (16021831/16777216) 9295836303262 9301634082831
private def v77 := cp (14386873/16777216) 7837873102220 7854194733677
private def v78 := cp (17532601/16777216) 10716571243131 10722960632143
private def p9 : CornerPoint qLo qHi := ⟨u0p217,u0p145,![v76,v77,v77,v78]⟩
private def e9 := CompactRay.narrowSlope p9 u0p39 u0p12
private def g3c : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) u0p535.cert.values.hi
private theorem g3 : MomentBlendGap q ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (g3c:ℝ) :=
  momentBlendGap_rational_separated u0p535 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p10 : CornerPoint qLo qHi := ⟨u0p163,u0p145,![(cp (7952317/8388608) 9188293657876 9194937948014),(cp (7252035/8388608) 7939310863621 7954970208428),(cp (6727747/8388608) 7049016035036 7070096197771),(cp (8300611/8388608) 9834247348817 9835651008729)]⟩
private def e10 := CompactRay.narrowSlope p10 u0p17 u0p12
private def p11 : CornerPoint qLo qHi := ⟨u0p163,u0p415,![(cp (16272913/16777216) 9527785396659 9531721691888),(cp (15184367/16777216) 8537571351218 8549105557271),(cp (14135791/16777216) 7622178899392 7639871592404),(cp (16232943/16777216) 9490720090827 9494957091400)]⟩
private def e11 := CompactRay.narrowSlope p11 u0p17 u0p100
private def g4c : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) u0p535.cert.values.hi
private theorem g4 : MomentBlendGap q ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (g4c:ℝ) :=
  momentBlendGap_rational_separated u0p535 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p12 : CornerPoint qLo qHi := ⟨u0p217,u0p145,![v76,v77,v77,v78]⟩
private def e12 := CompactRay.plain p12
private def v106 := cp (1888047/2097152) 8466396328985 8478440437484
private def p13 : CornerPoint qLo qHi := ⟨u0p217,u0p415,![(cp (2044113/2097152) 9602123299183 9605452825985),v106,v106,(cp (2150191/2097152) 10400291004420 10403807202752)]⟩
private def e13 := CompactRay.narrowSlope p13 u0p39 u0p100
private def g5c : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) u0p466.cert.values.hi
private theorem g5 : MomentBlendGap q ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (g5c:ℝ) :=
  momentBlendGap_rational_separated u0p466 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p14 : CornerPoint qLo qHi := ⟨u0p283,u0p276,![(cp (30599161/33554432) 8640472860762 8651260991375),(cp (33363975/33554432) 9910186032520 9910949525334),(cp (24975367/33554432) 6262497396822 6287574190185),(cp (28121095/33554432) 7557973752383 7576064628144)]⟩
private def e14 := CompactRay.narrowSlope p14 u0p62 u0p57
private def p15 : CornerPoint qLo qHi := ⟨u0p252,u0p415,![(cp (15045553/16777216) 8414196781726 8426611629049),(cp (16411727/16777216) 9656925121437 9659804216079),(cp (12741711/16777216) 6465608890414 6489729997197),(cp (14838863/16777216) 8231726932827 8245416055254)]⟩
private def e15 := CompactRay.narrowSlope p15 u0p49 u0p100
private def p16 : CornerPoint qLo qHi := ⟨u0p252,u0p276,![(cp (7669661/8388608) 8676072937944 8686600529375),(cp (8321123/8388608) 9872792676024 9873872014876),(cp (6486115/8388608) 6651986490007 6675182894993),(cp (7272547/8388608) 7974932093001 7990356251457)]⟩
private def e16 := CompactRay.narrowSlope p16 u0p49 u0p57
private def g6c : ℚ := cornerBlendUpper qHi (3/4:ℚ) (25/32:ℚ) u0p513.cert.values.hi
private theorem g6 : MomentBlendGap q ((3/4:ℚ):ℝ) ((25/32:ℚ):ℝ) (g6c:ℝ) :=
  momentBlendGap_rational_separated u0p513 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def g7c : ℚ := cornerBlendUpper qHi (7/8:ℚ) (29/32:ℚ) u0p535.cert.values.hi
private theorem g7 : MomentBlendGap q ((7/8:ℚ):ℝ) ((29/32:ℚ):ℝ) (g7c:ℝ) :=
  momentBlendGap_rational_separated u0p535 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p17 : CornerPoint qLo qHi := ⟨u0p145,u0p276,![(cp (15446817/16777216) 8772636364477 8782451036885),(cp (16534751/16777216) 9771910751009 9773836202684),(cp (13389023/16777216) 6993903337325 7015288863024),(cp (14961887/16777216) 8340157016705 8353093006202)]⟩
private def e17 := CompactRay.narrowSlope p17 u0p12 u0p57
private def g8c : ℚ := cornerBlendUpper qHi (25/32:ℚ) (13/16:ℚ) u0p489.cert.values.hi
private theorem g8 : MomentBlendGap q ((25/32:ℚ):ℝ) ((13/16:ℚ):ℝ) (g8c:ℝ) :=
  momentBlendGap_rational_separated u0p489 (B:=(25/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p18 : CornerPoint qLo qHi := ⟨u0p283,u0p399,![(cp (31068317/33554432) 8851385871132 8860612469293),(cp (33419107/33554432) 9936153916273 9936697366114),(cp (25030499/33554432) 6284422348266 6309398643514),(cp (27651939/33554432) 7359098790840 7378393482785)]⟩
private def e18 := CompactRay.narrowSlope p18 u0p62 u0p93
private def p19 : CornerPoint qLo qHi := ⟨u0p252,u0p399,![(cp (31133247/33554432) 8880723381058 8889729375857),(cp (33354177/33554432) 9905573673119 9906376189284),(cp (26014145/33554432) 6680326887219 6703378765609),(cp (28635585/33554432) 7778307501128 7795012855089)]⟩
private def e19 := CompactRay.narrowSlope p19 u0p49 u0p93
private def g9c : ℚ := cornerBlendUpper qHi (29/32:ℚ) (59/64:ℚ) u0p491.cert.values.hi
private theorem g9 : MomentBlendGap q ((29/32:ℚ):ℝ) ((59/64:ℚ):ℝ) (g9c:ℝ) :=
  momentBlendGap_rational_separated u0p491 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p20 : CornerPoint qLo qHi := ⟨u0p283,u0p163,![(cp (15772187/16777216) 9067314099246 9074897914706),(cp (16733669/16777216) 9958891901182 9959242205223),(cp (12539365/16777216) 6303626084836 6328513821092),(cp (13587941/16777216) 7159306206272 7179764325257)]⟩
private def e20 := CompactRay.narrowSlope p20 u0p62 u0p17
private def p21 : CornerPoint qLo qHi := ⟨u0p252,u0p163,![(cp (31595297/33554432) 9090525143654 9097929757183),(cp (33416415/33554432) 9934885367164 9935439579619),(cp (26076383/33554432) 6705676216284 6728597956019),(cp (28173535/33554432) 7580324475176 7598277261049)]⟩
private def e21 := CompactRay.narrowSlope p21 u0p49 u0p17
private def g10c : ℚ := cornerBlendUpper qHi (59/64:ℚ) (15/16:ℚ) u0p525.cert.values.hi
private theorem g10 : MomentBlendGap q ((59/64:ℚ):ℝ) ((15/16:ℚ):ℝ) (g10c:ℝ) :=
  momentBlendGap_rational_separated u0p525 (B:=(59/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p22 : CornerPoint qLo qHi := ⟨u0p145,u0p399,![(cp (31223689/33554432) 8921647729286 8930344622139),(cp (33263735/33554432) 9863035987685 9864197540126),(cp (26972279/33554432) 7074478688994 7095416533294),(cp (29593719/33554432) 8194826203046 8208768875996)]⟩
private def e22 := CompactRay.narrowSlope p22 u0p12 u0p93
private def p23 : CornerPoint qLo qHi := ⟨u0p145,u0p163,![(cp (31662739/33554432) 9121299355282 9128465601075),(cp (33348973/33554432) 9903124238434 9903947470905),(cp (27057517/33554432) 7109946150031 7130684459745),(cp (29154669/33554432) 8002967870312 8018205975337)]⟩
private def e23 := CompactRay.narrowSlope p23 u0p12 u0p17
private def v200 := cp (16092153/16777216) 9360586836954 9365869848302
private def v201 := cp (15889415/16777216) 9174362259362 9181115431484
private def v202 := cp (13792263/16777216) 7330683519801 7350146516973
private def v203 := cp (15365127/16777216) 8699217740000 8709575281696
private def p24 : CornerPoint qLo qHi := ⟨u0p415,u0p276,![v200,v201,v202,v203]⟩
private def e24 := CompactRay.narrowSlope p24 u0p100 u0p57
private def p25 : CornerPoint qLo qHi := ⟨u0p265,u0p276,![(cp (15720203/16777216) 9019992830912 9027940431511),(cp (16261365/16777216) 9517071134435 9521094478587),(cp (13639925/16777216) 7202766374210 7222975400352),(cp (15212789/16777216) 8562913819710 8574265254095)]⟩
private def e25 := CompactRay.narrowSlope p25 u0p53 u0p57
private def p26 : CornerPoint qLo qHi := ⟨u0p265,u0p163,![(cp (7943001/8388608) 9171239086872 9178016643820),(cp (8309927/8388608) 9851746704280 9853003282554),(cp (6999207/8388608) 7505106597856 7523521868206),(cp (7523495/8388608) 8415470555787 8427876388950)]⟩
private def e26 := CompactRay.narrowSlope p26 u0p53 u0p17
private def g11c : ℚ := cornerBlendUpper qHi (13/16:ℚ) (27/32:ℚ) u0p465.cert.values.hi
private theorem g11 : MomentBlendGap q ((13/16:ℚ):ℝ) ((27/32:ℚ):ℝ) (g11c:ℝ) :=
  momentBlendGap_rational_separated u0p465 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def g12c : ℚ := cornerBlendUpper qHi (29/32:ℚ) (15/16:ℚ) u0p491.cert.values.hi
private theorem g12 : MomentBlendGap q ((29/32:ℚ):ℝ) ((15/16:ℚ):ℝ) (g12c:ℝ) :=
  momentBlendGap_rational_separated u0p491 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p27 : CornerPoint qLo qHi := ⟨u0p415,u0p163,![(cp (7996319/8388608) 9269004956379 9275014927640),(cp (8256609/8388608) 9751748459814 9753841961364),(cp (7208033/8388608) 7863095544430 7879253533435),(cp (7732321/8388608) 8788686776580 8798382074400)]⟩
private def e27 := CompactRay.narrowSlope p27 u0p100 u0p17
private def g13c : ℚ := cornerBlendUpper qHi (27/32:ℚ) (7/8:ℚ) u0p490.cert.values.hi
private theorem g13 : MomentBlendGap q ((27/32:ℚ):ℝ) ((7/8:ℚ):ℝ) (g13c:ℝ) :=
  momentBlendGap_rational_separated u0p490 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p28 : CornerPoint qLo qHi := ⟨u0p283,u0p402,![(cp (32027425/33554432) 9288371699941 9294228578161),(cp (33508575/33554432) 9978347847537 9978532535780),(cp (25119967/33554432) 6320062220790 6344873766004),(cp (26692831/33554432) 6958660473317 6980239337780)]⟩
private def e28 := CompactRay.narrowSlope p28 u0p62 u0p94
private def p29 : CornerPoint qLo qHi := ⟨u0p252,u0p402,![(cp (32064903/33554432) 9305604726327 9311325090777),(cp (33471097/33554432) 9960664846873 9961000072299),(cp (26131065/33554432) 6727977240955 6750783818245),(cp (27703929/33554432) 7381040807850 7400204898584)]⟩
private def e29 := CompactRay.narrowSlope p29 u0p49 u0p94
private def g14c : ℚ := cornerBlendUpper qHi (15/16:ℚ) (61/64:ℚ) u0p466.cert.values.hi
private theorem g14 : MomentBlendGap q ((15/16:ℚ):ℝ) ((61/64:ℚ):ℝ) (g14c:ℝ) :=
  momentBlendGap_rational_separated u0p466 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p30 : CornerPoint qLo qHi := ⟨u0p283,u0p292,![(cp (32547745/33554432) 9528675823256 9532604879545),(cp (33512543/33554432) 9980220720743 9980389449480),(cp (25123935/33554432) 6321644608890 6346448799629),(cp (26172511/33554432) 6744898411224 6767617188529)]⟩
private def e30 := CompactRay.narrowSlope p30 u0p62 u0p66
private def p31 : CornerPoint qLo qHi := ⟨u0p252,u0p292,![(cp (2034259/2097152) 9528860965316 9532788516359),(cp (2094509/2097152) 9980032389169 9980202722889),(cp (1635757/2097152) 6744735436606 6767455061269),(cp (1701293/2097152) 7178023876244 7198374988330)]⟩
private def e31 := CompactRay.narrowSlope p31 u0p49 u0p66
private def g15c : ℚ := cornerBlendUpper qHi (61/64:ℚ) (31/32:ℚ) u0p527.cert.values.hi
private theorem g15 : MomentBlendGap q ((61/64:ℚ):ℝ) ((31/32:ℚ):ℝ) (g15c:ℝ) :=
  momentBlendGap_rational_separated u0p527 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p32 : CornerPoint qLo qHi := ⟨u0p387,u0p163,![(cp (15812385/16777216) 9103969138122 9111269726939),(cp (16693471/16777216) 9921000738195 9921672660806),(cp (13285599/16777216) 6908469934974 6930321521223),(cp (14334175/16777216) 7792418361852 7809033162133)]⟩
private def e32 := CompactRay.narrowSlope p32 u0p89 u0p17
private def p33 : CornerPoint qLo qHi := ⟨u0p387,u0p402,![(cp (32086625/33554432) 9315598269781 9321239345133),(cp (33449375/33554432) 9950421196868 9950843505982),(cp (26633631/33554432) 6934215486030 6955927563348),(cp (28206495/33554432) 7594384989330 7612250618193)]⟩
private def e33 := CompactRay.narrowSlope p33 u0p89 u0p94
private def g16c : ℚ := cornerBlendUpper qHi (25/32:ℚ) (51/64:ℚ) u0p489.cert.values.hi
private theorem g16 : MomentBlendGap q ((25/32:ℚ):ℝ) ((51/64:ℚ):ℝ) (g16c:ℝ) :=
  momentBlendGap_rational_separated u0p489 (B:=(25/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p34 : CornerPoint qLo qHi := ⟨u0p145,u0p402,![(cp (32112315/33554432) 9327422462127 9332969606666),(cp (33423685/33554432) 9938311340986 9938836483675),(cp (27132229/33554432) 7141087554100 7161649428147),(cp (28705093/33554432) 7808253647722 7824766570034)]⟩
private def e34 := CompactRay.narrowSlope p34 u0p12 u0p94
private def g17c : ℚ := cornerBlendUpper qHi (51/64:ℚ) (13/16:ℚ) u0p521.cert.values.hi
private theorem g17 : MomentBlendGap q ((51/64:ℚ):ℝ) ((13/16:ℚ):ℝ) (g17c:ℝ) :=
  momentBlendGap_rational_separated u0p521 (B:=(51/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p35 : CornerPoint qLo qHi := ⟨u0p145,u0p292,![(cp (8143175/8388608) 9540257877184 9544092710167),(cp (8371897/8388608) 9968444261853 9968713293042),(cp (6799033/8388608) 7167763393385 7188173214931),(cp (7061177/8388608) 7610698432389 7628462662184)]⟩
private def e35 := CompactRay.narrowSlope p35 u0p12 u0p66
private def v308 := cp (25152041/33554432) 6332857110126 6357609092060
private def p36 : CornerPoint qLo qHi := ⟨u0p283,u0p217,![(cp (33568215/33554432) 10006455642515 10006511259840),(cp (33540649/33554432) 9993490304513 9993545872595),v308,v308]⟩
private def e36 := CompactRay.narrowSlope p36 u0p62 u0p39
private def v314 := cp (3402055/4194304) 7176248503792 7196609783296
private def p37 : CornerPoint qLo qHi := ⟨u0p145,u0p217,![(cp (4200121/4194304) 10021802476451 10021990456603),(cp (4188487/4194304) 9978027376437 9978214795244),v314,v314]⟩
private def e37 := CompactRay.narrowSlope p37 u0p12 u0p39
private def g18c : ℚ := cornerBlendUpper qHi (31/32:ℚ) (1:ℚ) u0p492.cert.values.hi
private theorem g18 : MomentBlendGap q ((31/32:ℚ):ℝ) ((1:ℚ):ℝ) (g18c:ℝ) :=
  momentBlendGap_rational_separated u0p492 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p38 : CornerPoint qLo qHi := ⟨u0p265,u0p402,![(cp (32191803/33554432) 9364043006324 9369298434147),(cp (33344197/33554432) 9900876452853 9901718691653),(cp (28101317/33554432) 7549550396288 7567693168787),(cp (29674181/33554432) 8230168527614 8243868386495)]⟩
private def e38 := CompactRay.narrowSlope p38 u0p53 u0p94
private def p39 : CornerPoint qLo qHi := ⟨u0p390,u0p402,![(cp (32148531/33554432) 9344100797968 9349515234784),(cp (33387469/33554432) 9921248943152 9921918762991),(cp (27620301/33554432) 7345757996927 7365131823337),(cp (29193165/33554432) 8019722900487 8034849416450)]⟩
private def e39 := CompactRay.narrowSlope p39 u0p90 u0p94
private def p40 : CornerPoint qLo qHi := ⟨u0p390,u0p292,![(cp (8148997/8388608) 9551070930286 9554817688512),(cp (8366075/8388608) 9957459102812 9957821590619),(cp (6924283/8388608) 7378170811557 7397352016321),(cp (7186427/8388608) 7825771467613 7842171369802)]⟩
private def e40 := CompactRay.narrowSlope p40 u0p90 u0p66
private def g19c : ℚ := cornerBlendUpper qHi (13/16:ℚ) (53/64:ℚ) u0p465.cert.values.hi
private theorem g19 : MomentBlendGap q ((13/16:ℚ):ℝ) ((53/64:ℚ):ℝ) (g19c:ℝ) :=
  momentBlendGap_rational_separated u0p465 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p41 : CornerPoint qLo qHi := ⟨u0p265,u0p292,![(cp (8155971/8388608) 9564029513687 9567670584758),(cp (8359101/8388608) 9944306194273 9944780445917),(cp (7048381/8388608) 7588850500479 7606750462404),(cp (7310525/8388608) 8041040072300 8056024186079)]⟩
private def e41 := CompactRay.narrowSlope p41 u0p53 u0p66
private def g20c : ℚ := cornerBlendUpper qHi (53/64:ℚ) (27/32:ℚ) u0p522.cert.values.hi
private theorem g20 : MomentBlendGap q ((53/64:ℚ):ℝ) ((27/32:ℚ):ℝ) (g20c:ℝ) :=
  momentBlendGap_rational_separated u0p522 (B:=(53/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p42 : CornerPoint qLo qHi := ⟨u0p415,u0p402,![(cp (32309587/33554432) 9418404034196 9423224190224),(cp (33226413/33554432) 9845501990196 9846811085360),(cp (29032109/33554432) 7949710945627 7965301764571),(cp (30604973/33554432) 8643074198338 8653843333105)]⟩
private def e42 := CompactRay.narrowSlope p42 u0p100 u0p94
private def p43 : CornerPoint qLo qHi := ⟨u0p392,u0p402,![(cp (32244383/33554432) 9388295982842 9393357545072),(cp (33291617/33554432) 9876142555127 9877193647786),(cp (28573025/33554432) 7751391093244 7768268575373),(cp (30145889/33554432) 8438489183281 8450731838277)]⟩
private def e43 := CompactRay.narrowSlope p43 u0p91 u0p94
private def p44 : CornerPoint qLo qHi := ⟨u0p392,u0p292,![(cp (32657885/33554432) 9579832831380 9583344813080),(cp (33402403/33554432) 9928283468471 9928893670551),(cp (28683811/33554432) 7799080208457 7815652182287),(cp (29732387/33554432) 8255770047593 8269293210979)]⟩
private def e44 := CompactRay.narrowSlope p44 u0p91 u0p66
private def g21c : ℚ := cornerBlendUpper qHi (27/32:ℚ) (55/64:ℚ) u0p490.cert.values.hi
private theorem g21 : MomentBlendGap q ((27/32:ℚ):ℝ) ((55/64:ℚ):ℝ) (g21c:ℝ) :=
  momentBlendGap_rational_separated u0p490 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p45 : CornerPoint qLo qHi := ⟨u0p415,u0p292,![(cp (8175053/8388608) 9599519440815 9602870303690),(cp (8340019/8388608) 9908350502879 9909129527563),(cp (7291443/8388608) 8007799021833 8023004981727),(cp (7553587/8388608) 8468882242625 8480908627126)]⟩
private def e45 := CompactRay.narrowSlope p45 u0p100 u0p66
private def g22c : ℚ := cornerBlendUpper qHi (55/64:ℚ) (7/8:ℚ) u0p523.cert.values.hi
private theorem g22 : MomentBlendGap q ((55/64:ℚ):ℝ) ((7/8:ℚ):ℝ) (g22c:ℝ) :=
  momentBlendGap_rational_separated u0p523 (B:=(55/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p46 : CornerPoint qLo qHi := ⟨u0p145,u0p405,![(cp (4134321/4194304) 9774283520076 9776189171872),(cp (4188751/4194304) 9979024200340 9979203125452),(cp (3402319/4194304) 7177131154582 7197487379680),(cp (3467855/4194304) 7397478693727 7416544581578)]⟩
private def e46 := CompactRay.narrowSlope p46 u0p12 u0p96
private def p47 : CornerPoint qLo qHi := ⟨u0p265,u0p405,![(cp (33075005/33554432) 9774488208301 9776392151820),(cp (33509571/33554432) 9978817941621 9978998624283),(cp (28266691/33554432) 7620089008059 7637794734478),(cp (28790979/33554432) 7845314555590 7861587978629)]⟩
private def e47 := CompactRay.narrowSlope p47 u0p53 u0p96
private def g23c : ℚ := cornerBlendUpper qHi (31/32:ℚ) (63/64:ℚ) u0p492.cert.values.hi
private theorem g23 : MomentBlendGap q ((31/32:ℚ):ℝ) ((63/64:ℚ):ℝ) (g23c:ℝ) :=
  momentBlendGap_rational_separated u0p492 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def v409 := cp (14132095/16777216) 7619020429350 7636732817977
private def p48 : CornerPoint qLo qHi := ⟨u0p265,u0p217,![(cp (16800897/16777216) 10022189619791 10022380941605),(cp (16753535/16777216) 9977637530116 9977828270481),v409,v409]⟩
private def e48 := CompactRay.narrowSlope p48 u0p53 u0p39
private def g24c : ℚ := cornerBlendUpper qHi (63/64:ℚ) (1:ℚ) u0p528.cert.values.hi
private theorem g24 : MomentBlendGap q ((63/64:ℚ):ℝ) ((1:ℚ):ℝ) (g24c:ℝ) :=
  momentBlendGap_rational_separated u0p528 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p49 : CornerPoint qLo qHi := ⟨u0p415,u0p405,![(cp (4138185/4194304) 9788766420152 9790551111810),(cp (4184887/4194304) 9964437991249 9964741117802),(cp (3660599/4194304) 8059654707559 8074514080463),(cp (3726135/4194304) 8289547736931 8302836745147)]⟩
private def e49 := CompactRay.narrowSlope p49 u0p100 u0p96
private def v424 := cp (29311945/33554432) 8071502265704 8086282055493
private def p50 : CornerPoint qLo qHi := ⟨u0p415,u0p217,![(cp (33602615/33554432) 10022574425037 10022769068459),(cp (33506249/33554432) 9977250049210 9977444090851),v424,v424]⟩
private def e50 := CompactRay.narrowSlope p50 u0p100 u0p39
private def p51 : CornerPoint qLo qHi := ⟨u0p415,u0p396,![(cp (1000067/1048576) 9276753722867 9282702481655),(cp (982397/1048576) 9018309542648 9026270044948),(cp (851325/1048576) 7187100533093 7207399605647),(cp (966013/1048576) 8781091083312 8790842904927)]⟩
private def e51 := CompactRay.narrowSlope p51 u0p100 u0p92
private def p52 : CornerPoint qLo qHi := ⟨u0p276,u0p415,![v200,v203,v202,v201]⟩
private def e52 := CompactRay.narrowSlope p52 u0p57 u0p100
private def p53 : CornerPoint qLo qHi := ⟨u0p276,u0p396,![(cp (32367287/33554432) 9445076762650 9449682375766),(cp (31071561/33554432) 8852850766636 8862066369041),(cp (27925833/33554432) 7474964571142 7493563380711),(cp (31595849/33554432) 9090776868926 9098179536244)]⟩
private def e53 := CompactRay.narrowSlope p53 u0p57 u0p92
private def g25c : ℚ := cornerBlendUpper qHi (7/8:ℚ) (57/64:ℚ) u0p535.cert.values.hi
private theorem g25 : MomentBlendGap q ((7/8:ℚ):ℝ) ((57/64:ℚ):ℝ) (g25c:ℝ) :=
  momentBlendGap_rational_separated u0p535 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def v447 := cp (31438499/33554432) 9019125709268 9027079956324
private def p54 : CornerPoint qLo qHi := ⟨u0p276,u0p276,![(cp (32524637/33554432) 9517955625509 9521971787406),v447,(cp (28292771/33554432) 7631235259024 7648871416745),v447]⟩
private def e54 := CompactRay.narrowSlope p54 u0p57 u0p57
private def g26c : ℚ := cornerBlendUpper qHi (57/64:ℚ) (29/32:ℚ) u0p524.cert.values.hi
private theorem g26 : MomentBlendGap q ((57/64:ℚ):ℝ) ((29/32:ℚ):ℝ) (g26c:ℝ) :=
  momentBlendGap_rational_separated u0p524 (B:=(57/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p55 : CornerPoint qLo qHi := ⟨u0p276,u0p163,![(cp (32847865/33554432) 9668310660409 9671095843063),(cp (32163847/33554432) 9351157491199 9356515702721),(cp (29018119/33554432) 7943640113275 7959270946804),(cp (31115271/33554432) 8872597646659 8881664825262)]⟩
private def e55 := CompactRay.narrowSlope p55 u0p57 u0p17
private def p56 : CornerPoint qLo qHi := ⟨u0p163,u0p396,![(cp (16334645/16777216) 9585135915447 9588604529421),(cp (15384779/16777216) 8716859105477 8727086681735),(cp (14336203/16777216) 7794165810698 7810769381976),(cp (16171211/16777216) 9433579113657 9438277286807)]⟩
private def e56 := CompactRay.narrowSlope p56 u0p17 u0p92
private def p57 : CornerPoint qLo qHi := ⟨u0p163,u0p276,![(cp (16396807/16777216) 9643014168310 9646007851148),(cp (15584761/16777216) 8897129214208 8906011487122),(cp (14536185/16777216) 7967191386595 7982666767438),(cp (16109049/16777216) 9376168906707 9381327472858)]⟩
private def e57 := CompactRay.narrowSlope p57 u0p17 u0p57
private def v478 := cp (3996139/4194304) 9261581833601 9267650393400
private def p58 : CornerPoint qLo qHi := ⟨u0p163,u0p163,![(cp (4130325/4194304) 9759314188682 9761344672278),v478,(cp (3733995/4194304) 8317279761324 8330375651725),v478]⟩
private def e58 := CompactRay.narrowSlope p58 u0p17 u0p17
private def v484 := cp (7723965/8388608) 8773638241542 8783445469789
private def p59 : CornerPoint qLo qHi := ⟨u0p217,u0p276,![(cp (8266819/8388608) 9770868223705 9772802373341),v484,v484,(cp (8510397/8388608) 10229090395577 10231086060972)]⟩
private def e59 := CompactRay.narrowSlope p59 u0p39 u0p57
private def p60 : CornerPoint qLo qHi := ⟨u0p292,u0p276,![(cp (16396163/16777216) 9642413888979 9645412512653),(cp (15585405/16777216) 8897711934121 8906589807831),(cp (15061117/16777216) 8427996686345 8440313788363),(cp (16633981/16777216) 9865022571925 9866167391271)]⟩
private def e60 := CompactRay.narrowSlope p60 u0p66 u0p57
private def p61 : CornerPoint qLo qHi := ⟨u0p292,u0p163,![(cp (33072167/33554432) 9773158934051 9775073970709),(cp (31939545/33554432) 9248009224588 9254184778663),(cp (30890969/33554432) 8771436958034 8781260541011),(cp (32988121/33554432) 9733823376214 9736065984431)]⟩
private def e61 := CompactRay.narrowSlope p61 u0p66 u0p17
private def g27c : ℚ := cornerBlendUpper qHi (15/16:ℚ) (31/32:ℚ) u0p466.cert.values.hi
private theorem g27 : MomentBlendGap q ((15/16:ℚ):ℝ) ((31/32:ℚ):ℝ) (g27c:ℝ) :=
  momentBlendGap_rational_separated u0p466 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def v506 := cp (31584669/33554432) 9085679021740 9093121091494
private def p62 : CornerPoint qLo qHi := ⟨u0p217,u0p163,![(cp (33427043/33554432) 9939893939352 9940405650143),v506,v506,(cp (33681821/33554432) 10059723775696 10060239692934)]⟩
private def e62 := CompactRay.narrowSlope p62 u0p39 u0p17
private def p63 : CornerPoint qLo qHi := ⟨u0p276,u0p402,![(cp (32625493/33554432) 9564777143383 9568412112423),(cp (32910507/33554432) 9697550175233 9700093660033),(cp (29764779/33554432) 8270030158678 8283454610161),(cp (31337643/33554432) 8973309885337 8981614302711)]⟩
private def e63 := CompactRay.narrowSlope p63 u0p57 u0p94
private def p64 : CornerPoint qLo qHi := ⟨u0p276,u0p292,![(cp (16412861/16777216) 9657982731082 9660853106970),(cp (16617283/16777216) 9849331313243 9850608208484),(cp (15044419/16777216) 8413191640741 8425613600027),(cp (15568707/16777216) 8882607391989 8891599191875)]⟩
private def e64 := CompactRay.narrowSlope p64 u0p57 u0p66
private def p65 : CornerPoint qLo qHi := ⟨u0p163,u0p292,![(cp (33097451/33554432) 9785003909682 9786820043013),(cp (32962837/33554432) 9722001313011 9724342108052),(cp (30865685/33554432) 8760060685269 8769968715137),(cp (31914261/33554432) 9236408537145 9242675406889)]⟩
private def e65 := CompactRay.narrowSlope p65 u0p17 u0p66
private def p66 : CornerPoint qLo qHi := ⟨u0p276,u0p405,![(cp (33166763/33554432) 9817502141203 9819046297304),(cp (33417813/33554432) 9935544138178 9936092761664),(cp (30272085/33554432) 8494546498173 8506389541080),(cp (30796373/33554432) 8728902425636 8739041103882)]⟩
private def e66 := CompactRay.narrowSlope p66 u0p57 u0p96
private def v545 := cp (30359705/33554432) 8533548550357 8545111710532
private def p67 : CornerPoint qLo qHi := ⟨u0p276,u0p217,![(cp (33603431/33554432) 10022956892091 10023154837066),(cp (33505433/33554432) 9976864933618 9977062256256),v545,v545]⟩
private def e67 := CompactRay.narrowSlope p67 u0p57 u0p39
private def p68 : CornerPoint qLo qHi := ⟨u0p163,u0p405,![(cp (33323663/33554432) 9891214438231 9892138325744),(cp (33260913/33554432) 9861709800491 9862882521585),(cp (31163761/33554432) 8894522981782 8903424926309),(cp (31688049/33554432) 9132858371664 9139934857383)]⟩
private def e68 := CompactRay.narrowSlope p68 u0p17 u0p96
private def v559 := cp (15703703/16777216) 9004991920603 9013054403019
private def p69 : CornerPoint qLo qHi := ⟨u0p163,u0p217,![(cp (16802153/16777216) 10023367018910 10023568504345),(cp (16752279/16777216) 9976451978755 9976652819427),v559,v559]⟩
private def e69 := CompactRay.narrowSlope p69 u0p17 u0p39
private def v564 := cp (32644079/33554432) 9573414782344 9576979216512
private def p70 : CornerPoint qLo qHi := ⟨u0p292,u0p292,![(cp (33416209/33554432) 9934788296404 9935343332369),v564,(cp (31595503/33554432) 9090619084306 9098022971541),v564]⟩
private def e70 := CompactRay.narrowSlope p70 u0p66 u0p66
private def p71 : CornerPoint qLo qHi := ⟨u0p292,u0p402,![(cp (8309463/8388608) 9850874845977 9852138758431),(cp (8074537/8388608) 9413119484508 9417982071092),(cp (7812393/8388608) 8933372375147 8941980418158),(cp (8205609/8388608) 9656450423424 9659333431077)]⟩
private def e71 := CompactRay.narrowSlope p71 u0p66 u0p94
private def v578 := cp (7985753/8388608) 9249600356368 9255763376115
private def p72 : CornerPoint qLo qHi := ⟨u0p217,u0p402,![(cp (8398247/8388608) 10018062558149 10018218263562),v578,v578,(cp (8378969/8388608) 9981793977841 9981949297922)]⟩
private def e72 := CompactRay.narrowSlope p72 u0p39 u0p94
private def v584 := cp (16144281/16777216) 9408691820430 9413589938140
private def p73 : CornerPoint qLo qHi := ⟨u0p217,u0p292,![(cp (16885863/16777216) 10101951720128 10102834278766),v584,v584,(cp (16668569/16777216) 9897554536757 9898424856370)]⟩
private def e73 := CompactRay.narrowSlope p73 u0p39 u0p66
private def v590 := cp (8245213/8388608) 9730424060111 9732694913429
private def p74 : CornerPoint qLo qHi := ⟨u0p217,u0p217,![(cp (8532003/8388608) 10269929010787 10272285142248),v590,v590,v590]⟩
private def e74 := CompactRay.narrowSlope p74 u0p39 u0p39
private theorem f111111 : AdaptiveCornerCheck 1 rayProfiles q b111111 :=
  adaptiveCornerCheck_split _ true (adaptiveCornerCheck_split _ false (adaptiveCornerCheck_split _ false (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (1605109/1048576) (-13222903/16777216) (940535/524288) (-53961/32768) e0 e1 e2 e3 ![u0p466,u0p478,u0p489,u0p466] g0 g1) (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (173285/524288) (161857/524288) (338589/1048576) (-2355/65536) e2 e4 e5 e6 ![u0p466,u0p466,u0p489,u0p478] g2 g0) (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (4668615/1048576) (-55430021/16777216) (2500427/524288) (-83705/16384) e4 e3 e6 e7 ![u0p492,u0p492,u0p465,u0p492] g2 g2))) (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-2153897/2097152) (25108683/16777216) (-1466837/1048576) (31651/16384) e5 e6 e8 e9 ![u0p492,u0p491,u0p535,u0p467] g3 g0) (adaptiveCornerCheck_split _ false (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (341253/1048576) (5153047/16777216) (166179/524288) (-339/16384) e6 e7 e10 e11 ![u0p478,u0p466,u0p490,u0p478] g4 g2) (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-76587/524288) (3142363/4194304) (-402081/524288) (18603/16384) e10 e11 e12 e13 ![u0p478,u0p491,u0p491,u0p467] g5 g2)))) (adaptiveCornerCheck_split _ false (adaptiveCornerCheck_split _ true (adaptiveCornerCheck_split _ false (adaptiveCornerCheck_split _ true (adaptiveCornerCheck_split _ false (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-5758875/524288) (160216249/16777216) (-2705625/262144) (6685/512) e1 e14 e15 e16 ![u0p466,u0p478,u0p489,u0p491] g6 g7) (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-3156045/131072) (165924437/8388608) (-5475/256) (222991/8192) e15 e16 e3 e17 ![u0p466,u0p478,u0p465,u0p491] g8 g7)) (adaptiveCornerCheck_split _ false (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-399269/524288) (35554471/16777216) (-139071/65536) (14553/8192) e14 e18 e16 e19 ![u0p466,u0p478,u0p489,u0p535] g6 g9) (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-367055/524288) (17594247/8388608) (-550081/262144) (14007/8192) e18 e20 e19 e21 ![u0p492,u0p478,u0p489,u0p535] g6 g10)) (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-3457243/262144) (12402181/1048576) (-3306159/262144) (31137/2048) e16 e19 e17 e22 ![u0p466,u0p478,u0p465,u0p491] g8 g9) (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-461577/262144) (49090969/16777216) (-387453/131072) (2875/1024) e19 e21 e22 e23 ![u0p492,u0p478,u0p465,u0p491] g8 g10)))) (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (6231603/1048576) (-77390645/16777216) (3284735/524288) (-223231/32768) e3 e17 e7 e24 ![u0p492,u0p478,u0p490,u0p466] g2 g7) (adaptiveCornerCheck_split _ false (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-12710187/524288) (352283977/16777216) (-11619999/524288) (437507/16384) e17 e23 e25 e26 ![u0p492,u0p478,u0p490,u0p466] g11 g12) (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-975489/32768) (26907511/1048576) (-7067133/262144) (132657/4096) e25 e26 e24 e27 ![u0p492,u0p478,u0p535,u0p466] g13 g12)))) (adaptiveCornerCheck_split _ false (adaptiveCornerCheck_split _ true (adaptiveCornerCheck_split _ false (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-333335/524288) (17399427/8388608) (-543587/262144) (13445/8192) e20 e28 e21 e29 ![u0p492,u0p478,u0p489,u0p490] g6 g14) (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-1775009/524288) (71672439/16777216) (-143509/32768) (37079/8192) e28 e30 e29 e31 ![u0p478,u0p478,u0p489,u0p490] g6 g15)) (adaptiveCornerCheck_split _ true (adaptiveCornerCheck_split _ false (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-232389/262144) (38084929/16777216) (-148753/65536) (7751/4096) e21 e29 e32 e33 ![u0p492,u0p478,u0p465,u0p535] g16 g14) (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-512565/262144) (52373905/16777216) (-206485/65536) (12279/4096) e32 e33 e23 e34 ![u0p492,u0p478,u0p465,u0p535] g17 g14)) (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-229335/131072) (25115357/8388608) (-792497/262144) (2857/1024) e29 e31 e34 e35 ![u0p478,u0p478,u0p465,u0p535] g8 g15))) (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (1265359/1048576) (13262645/16777216) (-201303/262144) (-3899/16384) e30 e36 e35 e37 ![u0p493,u0p478,u0p465,u0p490] g0 g18)) (adaptiveCornerCheck_split _ true (adaptiveCornerCheck_split _ false (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-1371597/524288) (61382047/16777216) (-480817/131072) (29777/8192) e23 e34 e26 e38 ![u0p492,u0p478,u0p490,u0p491] g11 g14) (adaptiveCornerCheck_split _ false (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-70335/32768) (27819617/8388608) (-870497/262144) (101/32) e34 e35 e39 e40 ![u0p478,u0p478,u0p490,u0p535] g19 g15) (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-89883/32768) (31963793/8388608) (-1000241/262144) (961/256) e39 e40 e38 e41 ![u0p478,u0p478,u0p490,u0p491] g20 g15))) (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-677283/65536) (21330257/2097152) (-2735831/262144) (373/32) e26 e38 e27 e42 ![u0p492,u0p478,u0p535,u0p466] g13 g14) (adaptiveCornerCheck_split _ false (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-923755/262144) (18745225/4194304) (-1173203/262144) (18579/4096) e38 e41 e43 e44 ![u0p478,u0p478,u0p535,u0p491] g21 g15) (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-1198557/262144) (45047505/8388608) (-1409593/262144) (22877/4096) e43 e44 e42 e45 ![u0p478,u0p478,u0p535,u0p466] g22 g15)))) (adaptiveCornerCheck_split _ false (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-1336605/262144) (6153455/1048576) (-779573/131072) (50747/8192) e35 e46 e41 e47 ![u0p478,u0p478,u0p490,u0p535] g11 g23) (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (274179/262144) (4060007/4194304) (-127071/131072) (-389/8192) e46 e37 e47 e48 ![u0p493,u0p478,u0p490,u0p535] g11 g24)) (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-1197463/262144) (22735403/4194304) (-22297/4096) (45853/8192) e41 e47 e45 e49 ![u0p478,u0p478,u0p535,u0p491] g13 g23) (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-1374389/524288) (68154197/16777216) (-1065303/262144) (14827/4096) e47 e48 e49 e50 ![u0p493,u0p478,u0p535,u0p491] g13 g24)))))) (adaptiveCornerCheck_split _ true (adaptiveCornerCheck_split _ false (adaptiveCornerCheck_split _ false (adaptiveCornerCheck_split _ true (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (179437/524288) (4840525/16777216) (89487/262144) (-89/2048) e7 e51 e52 e53 ![u0p492,u0p466,u0p490,u0p492] g7 g25) (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-1255139/524288) (22491131/8388608) (-307377/131072) (6203/2048) e51 e24 e53 e54 ![u0p478,u0p492,u0p490,u0p492] g7 g26)) (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (15329439/524288) (-108930797/4194304) (7673271/262144) (-261129/8192) e24 e27 e54 e55 ![u0p478,u0p478,u0p535,u0p466] g7 g12)) (adaptiveCornerCheck_split _ true (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-396273/65536) (50989767/8388608) (-823415/131072) (59517/8192) e52 e53 e11 e56 ![u0p478,u0p466,u0p535,u0p492] g12 g25) (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-1660197/524288) (3545559/1048576) (-26655/8192) (16513/4096) e53 e54 e56 e57 ![u0p478,u0p466,u0p535,u0p492] g12 g26)) (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-1897707/524288) (31932023/8388608) (-975979/262144) (37121/8192) e54 e55 e57 e58 ![u0p478,u0p492,u0p491,u0p492] g12 g12))) (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (2035817/524288) (-1693013/524288) (495425/131072) (-7105/2048) e11 e57 e13 e59 ![u0p478,u0p466,u0p466,u0p493] g5 g7) (adaptiveCornerCheck_split _ false (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (1420371/524288) (-17839147/8388608) (150119/65536) (-30855/16384) e57 e58 e60 e61 ![u0p478,u0p492,u0p466,u0p478] g27 g12) (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (320899/65536) (-71229745/16777216) (2722153/524288) (-39963/8192) e60 e61 e59 e62 ![u0p478,u0p492,u0p492,u0p493] g18 g12)))) (adaptiveCornerCheck_split _ false (adaptiveCornerCheck_split _ true (adaptiveCornerCheck_split _ false (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-33139281/524288) (236707633/4194304) (-15369291/262144) (546683/8192) e27 e42 e55 e63 ![u0p478,u0p478,u0p491,u0p466] g7 g14) (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-5702887/262144) (171168745/8388608) (-5459569/262144) (47599/2048) e42 e45 e63 e64 ![u0p478,u0p478,u0p491,u0p466] g7 g15)) (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (2639373/524288) (-19518101/4194304) (2779257/524288) (-38497/8192) e55 e64 e58 e65 ![u0p478,u0p478,u0p466,u0p492] g12 g27)) (adaptiveCornerCheck_split _ false (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-55989/8192) (31053993/4194304) (-242685/32768) (64227/8192) e45 e49 e64 e66 ![u0p478,u0p478,u0p491,u0p466] g7 g23) (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-209151/32768) (123370953/16777216) (-1928067/262144) (60467/8192) e49 e50 e66 e67 ![u0p493,u0p478,u0p491,u0p466] g7 g24)) (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-6866839/524288) (219438719/16777216) (-1704469/131072) (114829/8192) e64 e66 e65 e68 ![u0p478,u0p478,u0p466,u0p492] g12 g23) (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-9462187/524288) (37591039/2097152) (-4699249/262144) (156025/8192) e66 e67 e68 e69 ![u0p493,u0p478,u0p466,u0p492] g12 g24)))) (adaptiveCornerCheck_split _ true (adaptiveCornerCheck_split _ false (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (9170451/524288) (-34250593/2097152) (9145167/524288) (-289191/16384) e58 e65 e61 e70 ![u0p478,u0p478,u0p492,u0p478] g27 g27) (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (46253/131072) (4163705/16777216) (104519/262144) (-65/2048) e61 e71 e62 e72 ![u0p493,u0p492,u0p492,u0p493] g18 g14) (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (192393/524288) (2353943/8388608) (47799/131072) (-381/8192) e71 e70 e72 e73 ![u0p493,u0p478,u0p492,u0p478] g18 g15))) (CompactRay.integerLeaf (main:=1) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-2146669/524288) (19880245/4194304) (-1120551/262144) (150569/32768) e65 e69 e73 e74 ![u0p493,u0p478,u0p478,u0p478] g5 g18)))))
def weights : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (17/100:ℚ), (17/100:ℚ), (17/100:ℚ)], ![(49/100:ℚ), (61/240:ℚ), (61/240:ℚ), (1/600:ℚ)], ![(49/100:ℚ), (221/500:ℚ), (17/500:ℚ), (17/500:ℚ)], ![(49/100:ℚ), (221/500:ℚ), (199/3000:ℚ), (1/600:ℚ)], ![(99/200:ℚ), (101/600:ℚ), (101/600:ℚ), (101/600:ℚ)], ![(99/200:ℚ), (151/600:ℚ), (151/600:ℚ), (1/600:ℚ)], ![(99/200:ℚ), (221/500:ℚ), (63/2000:ℚ), (63/2000:ℚ)], ![(99/200:ℚ), (221/500:ℚ), (23/375:ℚ), (1/600:ℚ)]]
def coeffs : Fin 8 → Fin 3 → ℚ := ![![(3355447011/10000000000:ℚ), (1635076733/5000000000:ℚ), (3374399523/10000000000:ℚ)], ![(511148857/2000000000:ℚ), (1276497479/5000000000:ℚ), (4891260757/10000000000:ℚ)], ![(676231427/10000000000:ℚ), (4700113057/10000000000:ℚ), (1155913879/2500000000:ℚ)], ![(169908491/2500000000:ℚ), (4432467417/10000000000:ℚ), (4887898619/10000000000:ℚ)], ![(332252573/1000000000:ℚ), (413991801/1250000000:ℚ), (1682769931/5000000000:ℚ)], ![(1265670457/5000000000:ℚ), (1266248961/5000000000:ℚ), (1234040291/2500000000:ℚ)], ![(313487981/5000000000:ℚ), (4686930403/10000000000:ℚ), (937218727/2000000000:ℚ)], ![(15742863/250000000:ℚ), (2217532721/5000000000:ℚ), (2467610019/5000000000:ℚ)]]
omit qRange in
theorem verified (x y : ℝ) (band : ((11/7:ℚ):ℝ)≤q ∧ q≤((301994/190537:ℚ):ℝ)) (hx : ((3/4:ℚ):ℝ)≤x ∧ x≤((1:ℚ):ℝ)) (hy : ((3/4:ℚ):ℝ)≤y ∧ y≤((1:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 8, RayBudget q (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 1 x y) h := by
  letI : Fact ((qLo:ℝ)≤q ∧ q≤(qHi:ℝ)) := ⟨band⟩
  have hX : b111111.horizontal.Contains x := hx
  have hY : b111111.vertical.Contains y := hy
  obtain ⟨h,H⟩ := f111111 (q:=q) x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv
end HlawkaCommonEdge1Chart1Piece111111
end

section
open HlawkaSchatten.Threshold
namespace HlawkaCommonEdge1Chart1

theorem verified {q : ℝ} (x y : ℝ) (band : ((11/7:ℚ):ℝ)≤q ∧ q≤((301994/190537:ℚ):ℝ)) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 8, RayBudget q (fun i => (HlawkaCommonEdge1Chart1Piece0.weights j i:ℝ)) (fun k => (HlawkaCommonEdge1Chart1Piece0.coeffs j k:ℝ)) (rayPoint 1 x y) h := by
  have xBounds := abs_le.mp hx
  have yBounds := abs_le.mp hy
  rcases le_or_gt y (0:ℝ) with sideRoot | sideRoot
  · apply HlawkaCommonEdge1Chart1Piece0.verified x y band
    · constructor
      · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using xBounds.1
      · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using xBounds.2
    · constructor
      · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using yBounds.1
      · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using sideRoot
  · rcases le_or_gt x (0:ℝ) with side1 | side1
    · rcases le_or_gt y (1/2:ℝ) with side10 | side10
      · rcases le_or_gt x (-1/2:ℝ) with side100 | side100
        · apply HlawkaCommonEdge1Chart1Piece1000.verified x y band
          · constructor
            · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using xBounds.1
            · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side100
          · constructor
            · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using sideRoot.le
            · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side10
        · rcases le_or_gt y (1/4:ℝ) with side1001 | side1001
          · apply HlawkaCommonEdge1Chart1Piece10010.verified x y band
            · constructor
              · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side100.le
              · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side1
            · constructor
              · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using sideRoot.le
              · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side1001
          · apply HlawkaCommonEdge1Chart1Piece10011.verified x y band
            · constructor
              · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side100.le
              · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side1
            · constructor
              · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side1001.le
              · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side10
      · apply HlawkaCommonEdge1Chart1Piece101.verified x y band
        · constructor
          · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using xBounds.1
          · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side1
        · constructor
          · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side10.le
          · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using yBounds.2
    · rcases le_or_gt y (1/2:ℝ) with side11 | side11
      · apply HlawkaCommonEdge1Chart1Piece110.verified x y band
        · constructor
          · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side1.le
          · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using xBounds.2
        · constructor
          · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using sideRoot.le
          · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side11
      · rcases le_or_gt x (1/2:ℝ) with side111 | side111
        · rcases le_or_gt x (1/4:ℝ) with side1110 | side1110
          · apply HlawkaCommonEdge1Chart1Piece11100.verified x y band
            · constructor
              · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side1.le
              · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side1110
            · constructor
              · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side11.le
              · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using yBounds.2
          · rcases le_or_gt y (3/4:ℝ) with side11101 | side11101
            · apply HlawkaCommonEdge1Chart1Piece111010.verified x y band
              · constructor
                · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side1110.le
                · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side111
              · constructor
                · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side11.le
                · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side11101
            · apply HlawkaCommonEdge1Chart1Piece111011.verified x y band
              · constructor
                · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side1110.le
                · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side111
              · constructor
                · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side11101.le
                · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using yBounds.2
        · rcases le_or_gt y (3/4:ℝ) with side1111 | side1111
          · apply HlawkaCommonEdge1Chart1Piece11110.verified x y band
            · constructor
              · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side111.le
              · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using xBounds.2
            · constructor
              · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side11.le
              · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side1111
          · rcases le_or_gt x (3/4:ℝ) with side11111 | side11111
            · apply HlawkaCommonEdge1Chart1Piece111110.verified x y band
              · constructor
                · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side111.le
                · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side11111
              · constructor
                · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side1111.le
                · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using yBounds.2
            · apply HlawkaCommonEdge1Chart1Piece111111.verified x y band
              · constructor
                · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side11111.le
                · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using xBounds.2
              · constructor
                · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side1111.le
                · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using yBounds.2

end HlawkaCommonEdge1Chart1
end

section
open HlawkaSchatten.Threshold HlawkaCommonPower0
set_option maxRecDepth 12000
set_option maxHeartbeats 25000000
set_option linter.unusedVariables false
namespace HlawkaCommonEdge1Chart2Piece0
private def qLo : ℚ := (11/7:ℚ)
private def qHi : ℚ := (301994/190537:ℚ)
private def cp (x : ℚ) (a b : ℕ) (h : (powerIntervalFromScaled x (a,b)).LinearValid x qLo qHi := by decide +kernel) := cornerPowerLinear qLo qHi x (a,b) h
private def cm (x : ℚ) (a : ℕ) (h : (powerIntervalFromScaled x (a,a+3)).LinearValid x qLo qLo := by decide +kernel) := cornerPowerLinear qLo qLo x (a,a+3) h
private def cc (x : ℚ) (a b : ℕ) (h : (powerIntervalFromScaled x (a,b)).LinearValid x qLo qLo := by decide +kernel) := cornerPowerLinear qLo qLo x (a,b) h
private def ci (x : ℚ) (a b : ℕ) (h : (powerIntervalFromScaled x (a,b)).LinearValid x (2-qHi) (2-qLo) := by decide +kernel) := cornerPowerLinear (2-qHi) (2-qLo) x (a,b) h
variable {q : ℝ} [qRange : Fact ((qLo:ℝ) ≤ q ∧ q ≤ (qHi:ℝ))]
private def rayProfiles : List RayProfile := [
  ⟨![(49/100:ℚ), (17/100:ℚ), (17/100:ℚ), (17/100:ℚ)],![(3355447011/10000000000:ℚ), (1635076733/5000000000:ℚ), (3374399523/10000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (61/240:ℚ), (61/240:ℚ), (1/600:ℚ)],![(511148857/2000000000:ℚ), (1276497479/5000000000:ℚ), (4891260757/10000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (221/500:ℚ), (17/500:ℚ), (17/500:ℚ)],![(676231427/10000000000:ℚ), (4700113057/10000000000:ℚ), (1155913879/2500000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (221/500:ℚ), (199/3000:ℚ), (1/600:ℚ)],![(169908491/2500000000:ℚ), (4432467417/10000000000:ℚ), (4887898619/10000000000:ℚ)]⟩,
  ⟨![(99/200:ℚ), (101/600:ℚ), (101/600:ℚ), (101/600:ℚ)],![(332252573/1000000000:ℚ), (413991801/1250000000:ℚ), (1682769931/5000000000:ℚ)]⟩,
  ⟨![(99/200:ℚ), (151/600:ℚ), (151/600:ℚ), (1/600:ℚ)],![(1265670457/5000000000:ℚ), (1266248961/5000000000:ℚ), (1234040291/2500000000:ℚ)]⟩,
  ⟨![(99/200:ℚ), (221/500:ℚ), (63/2000:ℚ), (63/2000:ℚ)],![(313487981/5000000000:ℚ), (4686930403/10000000000:ℚ), (937218727/2000000000:ℚ)]⟩,
  ⟨![(99/200:ℚ), (221/500:ℚ), (23/375:ℚ), (1/600:ℚ)],![(15742863/250000000:ℚ), (2217532721/5000000000:ℚ), (2467610019/5000000000:ℚ)]⟩
]
private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 2 p.weights p.coefficients)
private theorem hp : profiles.Forall (fun p => p.Nonneg) := by decide +kernel
private theorem qloPos : 0 < qLo := by norm_num [qLo]
private theorem qhiTwo : qHi < 2 := by norm_num [qHi]
private theorem qBounds : (qLo:ℝ) ≤ q ∧ q ≤ (qHi:ℝ) :=
  qRange.out
private theorem qOne : 1 < q :=
  (show (1:ℝ) < (qLo:ℝ) by norm_num [qLo]).trans_le qBounds.1
private theorem qTwo : q ≤ 2 :=
  qBounds.2.trans (by norm_num [qHi])
private theorem qloOne : 1 ≤ qLo := by norm_num [qLo]
private def b0 : RayRectangle := ⟨⟨(-1:ℚ),(0:ℚ)⟩,⟨(-1:ℚ),(1:ℚ)⟩⟩
private def v1 := cp (2092051/16777216) 368943542892 379486721267
private def p0 : CornerPoint qLo qHi := ⟨u0p217,u0p217,![v1,v1,v1,(cp (31462381/16777216) 26860411126088 27089961551847)]⟩
private def v4 := cp (12494449/33554432) 2089291933404 2117413252100
private def p1 : CornerPoint qLo qHi := ⟨u0p217,u0p118,![v4,(cp (21059983/33554432) 4779417433869 4809642176883),v4,(cp (46048881/33554432) 16444588568027 16515187569373)]⟩
private def p2 : CornerPoint qLo qHi := ⟨u0p118,u0p217,![u0p118,u0p118,u0p217,u0p217]⟩
private def v7 := cp (8003683/33554432) 1031393101555 1051595095892
private def v8 := cp (25550749/33554432) 6492704272569 6516693752236
private def p3 : CornerPoint qLo qHi := ⟨u0p118,u0p118,![v7,v8,v8,v7]⟩
private def g0c : ℚ := 4*(u0p122.cert.values.hi)
private theorem g0 : MomentBlendGap q ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (g0c:ℝ) :=
  momentBlendGap_rational_uniform u0p122 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo
private def v14 := cp (9783477/16777216) 4253628089289 4284789808823
private def p4 : CornerPoint qLo qHi := ⟨u0p217,u0p122,![v14,(cp (15382347/16777216) 8714675213032 8724918894636),v14,(cp (18172085/16777216) 11337173310082 11349434118359)]⟩
private def p5 : CornerPoint qLo qHi := ⟨u0p122,u0p118,![(cp (5524563/16777216) 1719409314932 1745453727306),(cp (11252653/16777216) 5309633301735 5338413266910),(cp (2864045/16777216) 606961014324 621657727491),(cp (13913171/16777216) 7432799504901 7451653331964)]⟩
private def v21 := cp (20901831/33554432) 4722655825812 4753006478912
private def p6 : CornerPoint qLo qHi := ⟨u0p122,u0p122,![v21,(cp (29429817/33554432) 8123007289646 8137439395303),(cp (4124615/33554432) 360664399123 371042887551),v21]⟩
private def g1c : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) u0p481.cert.values.hi
private theorem g1 : MomentBlendGap q ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (g1c:ℝ) :=
  momentBlendGap_rational_separated u0p481 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def g2c : ℚ := 4*(u0p124.cert.values.hi)
private theorem g2 : MomentBlendGap q ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (g2c:ℝ) :=
  momentBlendGap_rational_uniform u0p124 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo
private def p7 : CornerPoint qLo qHi := ⟨u0p118,u0p122,![(cp (5554371/8388608) 5202409269791 5231519310966),(cp (7028541/8388608) 7555021477901 7573130551853),(cp (2834237/8388608) 1790937782241 1817433016134),(cp (1360067/8388608) 559337861922 573281300572)]⟩
private def g3c : ℚ := 4*(u0p124.cert.values.hi)
private theorem g3 : MomentBlendGap q ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (g3c:ℝ) :=
  momentBlendGap_rational_uniform u0p124 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo
private def v37 := cp (26957417/33554432) 7068301327084 7089273770120
private def p8 : CornerPoint qLo qHi := ⟨u0p217,u0p217,![v37,(cp (40151447/33554432) 13258515942037 13290762660336),v37,v37]⟩
private def v41 := cp (5797923/16777216) 1856192833594 1883077910115
private def p9 : CornerPoint qLo qHi := ⟨u0p122,u0p217,![(cp (14186531/16777216) 7665588316773 7683009193690),(cp (19367901/16777216) 12531367504784 12555744757978),v41,v41]⟩
private def g4c : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) u0p481.cert.values.hi
private theorem g4 : MomentBlendGap q ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (g4c:ℝ) :=
  momentBlendGap_rational_separated u0p481 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p10 : CornerPoint qLo qHi := ⟨u0p122,u0p283,![(cp (12325667/16777216) 6134208288792 6159859971724),(cp (17034461/16777216) 10242000348310 10244109811816),(cp (3937059/16777216) 1005055560437 1024968051144),(cp (8131363/16777216) 3172777880738 3204032076013)]⟩
private def p11 : CornerPoint qLo qHi := ⟨u0p118,u0p283,![(cp (27108229/33554432) 7131078414885 7151697122995),(cp (31612027/33554432) 9098155568380 9105501161131),(cp (6446203/33554432) 731914065144 748439019912),(cp (1942405/33554432) 109333030659 113631413115)]⟩
private def g5c : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) u0p481.cert.values.hi
private theorem g5 : MomentBlendGap q ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (g5c:ℝ) :=
  momentBlendGap_rational_separated u0p481 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p12 : CornerPoint qLo qHi := ⟨u0p124,u0p283,![(cp (6402709/8388608) 6516921254412 6540792276723),(cp (8277355/8388608) 9790612958820 9792382215273),(cp (111253/8388608) 10578546555 11215904563),(cp (2208405/8388608) 1205974200580 1227954948913)]⟩
private def v64 := cp (4204543/33554432) 371804415221 382404124500
private def p13 : CornerPoint qLo qHi := ⟨u0p124,u0p217,![(cp (29370367/33554432) 8097015068695 8111622981868),(cp (37738497/33554432) 12028110199331 12047254875334),v64,v64]⟩
private def g6c : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) u0p516.cert.values.hi
private theorem g6 : MomentBlendGap q ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (g6c:ℝ) :=
  momentBlendGap_rational_separated u0p516 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def g7c : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) u0p513.cert.values.hi
private theorem g7 : MomentBlendGap q ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (g7c:ℝ) :=
  momentBlendGap_rational_separated u0p513 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p14 : CornerPoint qLo qHi := ⟨u0p118,u0p217,![u0p295,u0p342,u0p228,u0p228]⟩
private def g8c : ℚ := 4*(u0p127.cert.values.hi)
private theorem g8 : MomentBlendGap q ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (g8c:ℝ) :=
  momentBlendGap_rational_uniform u0p127 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo
private theorem f0 : AdaptiveCornerCheck 2 rayProfiles q b0 :=
  adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (10633991/8388608) (8773533/16777216) (8773533/16777216) (2168717/4194304) (CompactRay.plain p0) (CompactRay.plain p1) (CompactRay.plain p2) (CompactRay.plain p3) ![u0p533,u0p489,u0p478,u0p508] g0 g0) (adaptiveCornerCheck_split _ true (adaptiveCornerCheck_split _ false (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (9833931/8388608) (-4244297/8388608) (7173413/16777216) (-347525/524288) (CompactRay.plain p1) (CompactRay.plain p4) (CompactRay.plain p5) (CompactRay.plain p6) ![u0p534,u0p466,u0p486,u0p530] g1 g2) (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (11434051/8388608) (-5825193/8388608) (8773533/16777216) (-545137/524288) (CompactRay.plain p5) (CompactRay.plain p6) (CompactRay.plain p3) (CompactRay.plain p7) ![u0p464,u0p491,u0p489,u0p490] g3 g2)) (adaptiveCornerCheck_split _ false (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (7134499/8388608) (836609/8388608) (2092507/16777216) (-631/32768) (CompactRay.plain p4) (CompactRay.plain p8) (CompactRay.plain p6) (CompactRay.plain p9) ![u0p535,u0p496,u0p465,u0p494] g1 g4) (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (9355439/8388608) (-696441/4194304) (2170611/8388608) (-570621/1048576) (CompactRay.plain p6) (CompactRay.plain p10) (CompactRay.plain p7) (CompactRay.plain p11) ![u0p465,u0p493,u0p482,u0p534] g3 g5) (adaptiveCornerCheck_split _ false (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (3348211/4194304) (198485/2097152) (49965/524288) (-37803/1048576) (CompactRay.plain p10) (CompactRay.plain p9) (CompactRay.plain p12) (CompactRay.plain p13) ![u0p491,u0p495,u0p533,u0p481] g6 g7) (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (2176973/2097152) (-29393/1048576) (2604615/16777216) (-552345/1048576) (CompactRay.plain p12) (CompactRay.plain p13) (CompactRay.plain p11) (CompactRay.plain p14) ![u0p466,u0p536,u0p510,u0p511] g8 g7)))))
def weights : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (17/100:ℚ), (17/100:ℚ), (17/100:ℚ)], ![(49/100:ℚ), (61/240:ℚ), (61/240:ℚ), (1/600:ℚ)], ![(49/100:ℚ), (221/500:ℚ), (17/500:ℚ), (17/500:ℚ)], ![(49/100:ℚ), (221/500:ℚ), (199/3000:ℚ), (1/600:ℚ)], ![(99/200:ℚ), (101/600:ℚ), (101/600:ℚ), (101/600:ℚ)], ![(99/200:ℚ), (151/600:ℚ), (151/600:ℚ), (1/600:ℚ)], ![(99/200:ℚ), (221/500:ℚ), (63/2000:ℚ), (63/2000:ℚ)], ![(99/200:ℚ), (221/500:ℚ), (23/375:ℚ), (1/600:ℚ)]]
def coeffs : Fin 8 → Fin 3 → ℚ := ![![(3355447011/10000000000:ℚ), (1635076733/5000000000:ℚ), (3374399523/10000000000:ℚ)], ![(511148857/2000000000:ℚ), (1276497479/5000000000:ℚ), (4891260757/10000000000:ℚ)], ![(676231427/10000000000:ℚ), (4700113057/10000000000:ℚ), (1155913879/2500000000:ℚ)], ![(169908491/2500000000:ℚ), (4432467417/10000000000:ℚ), (4887898619/10000000000:ℚ)], ![(332252573/1000000000:ℚ), (413991801/1250000000:ℚ), (1682769931/5000000000:ℚ)], ![(1265670457/5000000000:ℚ), (1266248961/5000000000:ℚ), (1234040291/2500000000:ℚ)], ![(313487981/5000000000:ℚ), (4686930403/10000000000:ℚ), (937218727/2000000000:ℚ)], ![(15742863/250000000:ℚ), (2217532721/5000000000:ℚ), (2467610019/5000000000:ℚ)]]
omit qRange in
theorem verified (x y : ℝ) (band : ((11/7:ℚ):ℝ)≤q ∧ q≤((301994/190537:ℚ):ℝ)) (hx : ((-1:ℚ):ℝ)≤x ∧ x≤((0:ℚ):ℝ)) (hy : ((-1:ℚ):ℝ)≤y ∧ y≤((1:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 8, RayBudget q (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 2 x y) h := by
  letI : Fact ((qLo:ℝ)≤q ∧ q≤(qHi:ℝ)) := ⟨band⟩
  have hX : b0.horizontal.Contains x := hx
  have hY : b0.vertical.Contains y := hy
  obtain ⟨h,H⟩ := f0 (q:=q) x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv
end HlawkaCommonEdge1Chart2Piece0
end

section
open HlawkaSchatten.Threshold HlawkaCommonPower0
set_option maxRecDepth 12000
set_option maxHeartbeats 25000000
set_option linter.unusedVariables false
namespace HlawkaCommonEdge1Chart2Piece1
private def qLo : ℚ := (11/7:ℚ)
private def qHi : ℚ := (301994/190537:ℚ)
private def cp (x : ℚ) (a b : ℕ) (h : (powerIntervalFromScaled x (a,b)).LinearValid x qLo qHi := by decide +kernel) := cornerPowerLinear qLo qHi x (a,b) h
private def cm (x : ℚ) (a : ℕ) (h : (powerIntervalFromScaled x (a,a+3)).LinearValid x qLo qLo := by decide +kernel) := cornerPowerLinear qLo qLo x (a,a+3) h
private def cc (x : ℚ) (a b : ℕ) (h : (powerIntervalFromScaled x (a,b)).LinearValid x qLo qLo := by decide +kernel) := cornerPowerLinear qLo qLo x (a,b) h
private def ci (x : ℚ) (a b : ℕ) (h : (powerIntervalFromScaled x (a,b)).LinearValid x (2-qHi) (2-qLo) := by decide +kernel) := cornerPowerLinear (2-qHi) (2-qLo) x (a,b) h
variable {q : ℝ} [qRange : Fact ((qLo:ℝ) ≤ q ∧ q ≤ (qHi:ℝ))]
private def rayProfiles : List RayProfile := [
  ⟨![(49/100:ℚ), (17/100:ℚ), (17/100:ℚ), (17/100:ℚ)],![(3355447011/10000000000:ℚ), (1635076733/5000000000:ℚ), (3374399523/10000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (61/240:ℚ), (61/240:ℚ), (1/600:ℚ)],![(511148857/2000000000:ℚ), (1276497479/5000000000:ℚ), (4891260757/10000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (221/500:ℚ), (17/500:ℚ), (17/500:ℚ)],![(676231427/10000000000:ℚ), (4700113057/10000000000:ℚ), (1155913879/2500000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (221/500:ℚ), (199/3000:ℚ), (1/600:ℚ)],![(169908491/2500000000:ℚ), (4432467417/10000000000:ℚ), (4887898619/10000000000:ℚ)]⟩,
  ⟨![(99/200:ℚ), (101/600:ℚ), (101/600:ℚ), (101/600:ℚ)],![(332252573/1000000000:ℚ), (413991801/1250000000:ℚ), (1682769931/5000000000:ℚ)]⟩,
  ⟨![(99/200:ℚ), (151/600:ℚ), (151/600:ℚ), (1/600:ℚ)],![(1265670457/5000000000:ℚ), (1266248961/5000000000:ℚ), (1234040291/2500000000:ℚ)]⟩,
  ⟨![(99/200:ℚ), (221/500:ℚ), (63/2000:ℚ), (63/2000:ℚ)],![(313487981/5000000000:ℚ), (4686930403/10000000000:ℚ), (937218727/2000000000:ℚ)]⟩,
  ⟨![(99/200:ℚ), (221/500:ℚ), (23/375:ℚ), (1/600:ℚ)],![(15742863/250000000:ℚ), (2217532721/5000000000:ℚ), (2467610019/5000000000:ℚ)]⟩
]
private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 2 p.weights p.coefficients)
private theorem hp : profiles.Forall (fun p => p.Nonneg) := by decide +kernel
private theorem qloPos : 0 < qLo := by norm_num [qLo]
private theorem qhiTwo : qHi < 2 := by norm_num [qHi]
private theorem qBounds : (qLo:ℝ) ≤ q ∧ q ≤ (qHi:ℝ) :=
  qRange.out
private theorem qOne : 1 < q :=
  (show (1:ℝ) < (qLo:ℝ) by norm_num [qLo]).trans_le qBounds.1
private theorem qTwo : q ≤ 2 :=
  qBounds.2.trans (by norm_num [qHi])
private theorem qloOne : 1 ≤ qLo := by norm_num [qLo]
private def b1 : RayRectangle := ⟨⟨(0:ℚ),(1:ℚ)⟩,⟨(-1:ℚ),(1:ℚ)⟩⟩
private def p0 : CornerPoint qLo qHi := ⟨u0p118,u0p217,![u0p118,u0p118,u0p217,u0p217]⟩
private def v2 := cp (8003683/33554432) 1031393101555 1051595095892
private def v3 := cp (25550749/33554432) 6492704272569 6516693752236
private def p1 : CornerPoint qLo qHi := ⟨u0p118,u0p118,![v2,v3,v3,v2]⟩
private def v5 := cp (2580809/16777216) 514615065109 527819089933
private def p2 : CornerPoint qLo qHi := ⟨u0p122,u0p217,![v5,v5,(cp (22585015/16777216) 15954095761256 16018410954613),(cp (10969417/16777216) 5099373303357 5128782805493)]⟩
private def p3 : CornerPoint qLo qHi := ⟨u0p122,u0p118,![(cp (3855913/8388608) 2917264588867 2948114655592),(cp (4532695/8388608) 3769524587094 3801059358805),(cp (8726999/8388608) 10641168653917 10646865605756),(cp (338391/8388608) 61678328583 64417306673)]⟩
private def g0c : ℚ := 4*(u0p124.cert.values.hi)
private theorem g0 : MomentBlendGap q ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (g0c:ℝ) :=
  momentBlendGap_rational_uniform u0p124 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo
private def g1c : ℚ := 4*(u0p122.cert.values.hi)
private theorem g1 : MomentBlendGap q ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (g1c:ℝ) :=
  momentBlendGap_rational_uniform u0p122 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo
private def v17 := cp (4597451/16777216) 1285078522248 1307791402540
private def p4 : CornerPoint qLo qHi := ⟨u0p217,u0p217,![v17,v17,(cp (28956981/16777216) 23576592324114 23751389788615),v17]⟩
private def v20 := cp (8913825/33554432) 1223375035108 1245520570450
private def p5 : CornerPoint qLo qHi := ⟨u0p217,u0p118,![(cp (24640607/33554432) 6129978096750 6155648350188),v20,(cp (42468257/33554432) 14480381358801 14526624732736),v20]⟩
private def g2c : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) u0p481.cert.values.hi
private theorem g2 : MomentBlendGap q ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (g2c:ℝ) :=
  momentBlendGap_rational_separated u0p481 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p6 : CornerPoint qLo qHi := ⟨u0p118,u0p124,![(cp (13614543/33554432) 2393844713595 2423247919439),(cp (28328497/33554432) 7646513842133 7664054415013),(cp (19939889/33554432) 4382838165806 4413818497366),(cp (5225935/33554432) 524815498127 538191038332)]⟩
private def p7 : CornerPoint qLo qHi := ⟨u0p124,u0p118,![(cp (5485915/16777216) 1700383775640 1726304013499),(cp (11291301/16777216) 5338566168100 5367253893518),(cp (15485605/16777216) 8807576633167 8817131119884),(cp (1291611/16777216) 171792628138 177858959437)]⟩
private def v36 := cp (3292317/4194304) 6812838611114 6835201241282
private def p8 : CornerPoint qLo qHi := ⟨u0p124,u0p124,![(cp (1950563/4194304) 2971666654263 3002618260357),v36,v36,(cp (146589/4194304) 49137081939 51418845577)]⟩
private def g3c : ℚ := 4*(u0p127.cert.values.hi)
private theorem g3 : MomentBlendGap q ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (g3c:ℝ) :=
  momentBlendGap_rational_uniform u0p127 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo
private def p9 : CornerPoint qLo qHi := ⟨u0p118,u0p122,![(cp (5554371/8388608) 5202409269791 5231519310966),(cp (7028541/8388608) 7555021477901 7573130551853),(cp (2834237/8388608) 1790937782241 1817433016134),(cp (1360067/8388608) 559337861922 573281300572)]⟩
private def p10 : CornerPoint qLo qHi := ⟨u0p124,u0p122,![(cp (11184153/16777216) 5258495203233 5287434913046),(cp (13981671/16777216) 7490884019964 7509386021947),(cp (9787367/16777216) 4256309018702 4287467311242),(cp (1398759/16777216) 194922472988 201588016233)]⟩
private def g4c : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) u0p516.cert.values.hi
private theorem g4 : MomentBlendGap q ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (g4c:ℝ) :=
  momentBlendGap_rational_separated u0p516 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p11 : CornerPoint qLo qHi := ⟨u0p122,u0p124,![(cp (19156869/33554432) 4113200966910 4144521824015),(cp (22786171/33554432) 5415041856657 5443479365770),(cp (31174779/33554432) 8899507686775 8908372001541),(cp (6008955/33554432) 654803165633 670223963188)]⟩
private def v60 := cp (6983533/8388608) 7478485729067 7497063150922
private def p12 : CornerPoint qLo qHi := ⟨u0p122,u0p122,![(cp (5599379/8388608) 5269383118908 5298289170488),v60,v60,(cp (2789229/8388608) 1746070813839 1772286198769)]⟩
private def v65 := cp (3608943/8388608) 2626712740657 2656869312224
private def p13 : CornerPoint qLo qHi := ⟨u0p217,u0p124,![(cp (6876817/8388608) 7298168400545 7317822839318),v65,(cp (9900399/8388608) 12974313745339 13003442310045),v65]⟩
private def v69 := cp (30094707/33554432) 8415792777831 8428196330454
private def v70 := cp (20236941/33554432) 4486774765911 4517585570753
private def v71 := cp (37014157/33554432) 11667319679548 11682825397743
private def p14 : CornerPoint qLo qHi := ⟨u0p217,u0p122,![v69,v70,v71,v70]⟩
private def v76 := cp (27108229/33554432) 7131078414885 7151697122995
private def v77 := cp (31612027/33554432) 9098155568380 9105501161131
private def v78 := cp (6446203/33554432) 731914065144 748439019912
private def v79 := cp (1942405/33554432) 109333030659 113631413115
private def p15 : CornerPoint qLo qHi := ⟨u0p118,u0p283,![v76,v77,v78,v79]⟩
private def v80 := cp (28588199/33554432) 7757916535431 7774752360622
private def v81 := cp (30132057/33554432) 8432353226614 8444639431273
private def v82 := cp (13354841/33554432) 2321874808895 2351006749695
private def v83 := cp (4966233/33554432) 484083718219 496763736948
private def p16 : CornerPoint qLo qHi := ⟨u0p124,u0p283,![v80,v81,v82,v83]⟩
private def g5c : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) u0p481.cert.values.hi
private theorem g5 : MomentBlendGap q ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (g5c:ℝ) :=
  momentBlendGap_rational_separated u0p481 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p17 : CornerPoint qLo qHi := ⟨u0p118,u0p283,![v76,v77,v78,v79]⟩
private def e17 := CompactRay.plain p17
private def v86 := cp (29312789/33554432) 8071870627712 8086647940752
private def v87 := cp (33601771/33554432) 10022178839697 10022370068460
private def v88 := cp (4241643/33554432) 377017642575 387719873501
private def v89 := cp (47339/33554432) 303399984 331584667
private def p18 : CornerPoint qLo qHi := ⟨u0p118,u0p415,![v86,v87,v88,v89]⟩
private def e18 := CompactRay.narrowSlope p18 u0p0 u0p100
private def p19 : CornerPoint qLo qHi := ⟨u0p124,u0p283,![v80,v81,v82,v83]⟩
private def e19 := CompactRay.plain p19
private def v96 := cp (30604277/33554432) 8642762667113 8653534077136
private def v97 := cp (32310283/33554432) 9418725605197 9423543178466
private def v98 := cp (11338763/33554432) 1791392247092 1817890265801
private def v99 := cp (7144459/33554432) 861495533453 879720800022
private def p20 : CornerPoint qLo qHi := ⟨u0p124,u0p415,![v96,v97,v98,v99]⟩
private def e20 := CompactRay.narrowSlope p20 u0p6 u0p100
private def g6c : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) u0p513.cert.values.hi
private theorem g6 : MomentBlendGap q ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (g6c:ℝ) :=
  momentBlendGap_rational_separated u0p513 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p21 : CornerPoint qLo qHi := ⟨u0p118,u0p415,![v86,v87,v88,v89]⟩
private def p22 : CornerPoint qLo qHi := ⟨u0p118,u0p217,![u0p295,u0p342,u0p228,u0p228]⟩
private def p23 : CornerPoint qLo qHi := ⟨u0p127,u0p415,![(cp (1880523/2097152) 8412983349872 8425406782811),(cp (2051637/2097152) 9658201905976 9661070474901),(cp (478773/2097152) 962157449134 981585570839),(cp (216629/2097152) 273756454987 282297901269)]⟩
private def v118 := cp (5666895/33554432) 596715713295 611253199254
private def p24 : CornerPoint qLo qHi := ⟨u0p127,u0p217,![(cp (32081841/33554432) 9313396976358 9319055524647),(cp (35027023/33554432) 10698241196928 10704461831956),v118,v118]⟩
private def g7c : ℚ := 4*(u0p120.cert.values.hi)
private theorem g7 : MomentBlendGap q ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (g7c:ℝ) :=
  momentBlendGap_rational_uniform u0p120 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo
private def g8c : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) u0p535.cert.values.hi
private theorem g8 : MomentBlendGap q ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (g8c:ℝ) :=
  momentBlendGap_rational_separated u0p535 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p25 : CornerPoint qLo qHi := ⟨u0p124,u0p415,![v96,v97,v98,v99]⟩
private def v120 := cp (16297345/16777216) 9550468125701 9554219796636
private def v121 := cp (17257087/16777216) 10453126761943 10457117189432
private def v122 := cp (4674175/16777216) 1319234961770 1342250841951
private def p26 : CornerPoint qLo qHi := ⟨u0p124,u0p217,![v120,v121,v122,v122]⟩
private def g9c : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) u0p537.cert.values.hi
private theorem g9 : MomentBlendGap q ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (g9c:ℝ) :=
  momentBlendGap_rational_separated u0p537 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def v125 := cp (29296947/33554432) 8064957455247 8079781226470
private def v126 := cp (29423309/33554432) 8120160419056 8134611814961
private def v127 := cp (21034701/33554432) 4770326786209 4800572082380
private def v128 := cp (12646093/33554432) 2129625126928 2157936961912
private def p27 : CornerPoint qLo qHi := ⟨u0p122,u0p283,![v125,v126,v127,v128]⟩
private def p28 : CornerPoint qLo qHi := ⟨u0p124,u0p415,![v96,v97,v98,v99]⟩
private def e28 := CompactRay.plain p28
private def p29 : CornerPoint qLo qHi := ⟨u0p122,u0p283,![v125,v126,v127,v128]⟩
private def e29 := CompactRay.plain p29
private def v129 := cp (31424321/33554432) 9012679872414 9020683504441
private def v130 := cp (31490239/33554432) 9042663028835 9050436612714
private def v131 := cp (18907327/33554432) 4028603522550 4060000595755
private def v132 := cp (14713023/33554432) 2707119217370 2737494011969
private def p30 : CornerPoint qLo qHi := ⟨u0p122,u0p415,![v129,v130,v131,v132]⟩
private def e30 := CompactRay.narrowSlope p30 u0p4 u0p100
private def v139 := cp (15801245/16777216) 9093805526244 9101184772901
private def v140 := cp (16704611/16777216) 9931496108519 9932079069364
private def v141 := cp (5170275/16777216) 1547951179200 1572808648720
private def v142 := cp (4121699/16777216) 1080781043358 1101510375691
private def p31 : CornerPoint qLo qHi := ⟨u0p124,u0p163,![v139,v140,v141,v142]⟩
private def e31 := CompactRay.narrowSlope p31 u0p6 u0p17
private def p32 : CornerPoint qLo qHi := ⟨u0p122,u0p163,![(cp (253333/262144) 9472535243881 9476919327406),(cp (254571/262144) 9546009294052 9549797293362),(cp (139883/262144) 3695403612574 3726950257411),(cp (123499/262144) 3033283728120 3064340058661)]⟩
private def e32 := CompactRay.narrowSlope p32 u0p4 u0p17
private def g10c : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) u0p535.cert.values.hi
private theorem g10 : MomentBlendGap q ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (g10c:ℝ) :=
  momentBlendGap_rational_separated u0p535 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p33 : CornerPoint qLo qHi := ⟨u0p124,u0p163,![v139,v140,v141,v142]⟩
private def e33 := CompactRay.plain p33
private def p34 : CornerPoint qLo qHi := ⟨u0p124,u0p217,![v120,v121,v122,v122]⟩
private def e34 := CompactRay.plain p34
private def p35 : CornerPoint qLo qHi := ⟨u0p285,u0p163,![(cp (8009537/8388608) 9293301114975 9299118971797),(cp (8243391/8388608) 9727016298694 9729315457191),(cp (3524799/8388608) 2530309137540 2560176223462),(cp (3000511/8388608) 1960300632959 1987767142648)]⟩
private def e35 := CompactRay.narrowSlope p35 u0p64 u0p17
private def v169 := cp (13103613/33554432) 2253027861025 2281882416554
private def p36 : CornerPoint qLo qHi := ⟨u0p285,u0p217,![(cp (33033731/33554432) 9755162692563 9757227761767),(cp (34075133/33554432) 10244934652872 10247070001291),v169,v169]⟩
private def e36 := CompactRay.narrowSlope p36 u0p64 u0p39
private def g11c : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) u0p516.cert.values.hi
private theorem g11 : MomentBlendGap q ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (g11c:ℝ) :=
  momentBlendGap_rational_separated u0p516 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def g12c : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) u0p466.cert.values.hi
private theorem g12 : MomentBlendGap q ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (g12c:ℝ) :=
  momentBlendGap_rational_separated u0p466 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def v176 := cp (8452853/16777216) 3373885855911 3405333578044
private def p37 : CornerPoint qLo qHi := ⟨u0p122,u0p217,![(cp (16712971/16777216) 9939375036668 9939891151747),(cp (16841461/16777216) 10060240520969 10060760915521),v176,v176]⟩
private def e37 := CompactRay.narrowSlope p37 u0p4 u0p39
private def g13c : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) u0p533.cert.values.hi
private theorem g13 : MomentBlendGap q ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (g13c:ℝ) :=
  momentBlendGap_rational_separated u0p533 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def v182 := cp (13196365/16777216) 6835070065584 6857314904488
private def v183 := cp (11969459/16777216) 5855615888684 5882436783527
private def v184 := cp (16163763/16777216) 9426693635564 9431447182368
private def v185 := cp (7775155/16777216) 2955325650246 2986247658898
private def p38 : CornerPoint qLo qHi := ⟨u0p283,u0p122,![v182,v183,v184,v185]⟩
private def v186 := cp (29431053/33554432) 8123548009204 8137976450017
private def v187 := cp (29289203/33554432) 8061578904295 8076425361913
private def v188 := cp (20900595/33554432) 4722213204913 4752564817098
private def p39 : CornerPoint qLo qHi := ⟨u0p283,u0p283,![v186,v187,v187,v188]⟩
private def p40 : CornerPoint qLo qHi := ⟨u0p283,u0p122,![v182,v183,v184,v185]⟩
private def e40 := CompactRay.plain p40
private def p41 : CornerPoint qLo qHi := ⟨u0p283,u0p283,![v186,v187,v187,v188]⟩
private def e41 := CompactRay.plain p41
private def p42 : CornerPoint qLo qHi := ⟨u0p217,u0p122,![v69,v70,v71,v70]⟩
private def e42 := CompactRay.plain p42
private def v190 := cp (6558445/8388608) 6769941446444 6792529619815
private def p43 : CornerPoint qLo qHi := ⟨u0p217,u0p283,![(cp (8121619/8388608) 9500261835426 9504421542229),v190,(cp (8655597/8388608) 10504675202019 10509130541031),v190]⟩
private def e43 := CompactRay.narrowSlope p43 u0p39 u0p62
private def g14c : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) u0p513.cert.values.hi
private theorem g14 : MomentBlendGap q ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (g14c:ℝ) :=
  momentBlendGap_rational_separated u0p513 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p44 : CornerPoint qLo qHi := ⟨u0p122,u0p415,![v129,v130,v131,v132]⟩
private def e44 := CompactRay.plain p44
private def p45 : CornerPoint qLo qHi := ⟨u0p283,u0p415,![(cp (32252927/33554432) 9392239162718 9397269155039),(cp (30661633/33554432) 8668449244465 8679032734262),(cp (26467329/33554432) 6865715754942 6887797214137),(cp (22273025/33554432) 5223037389424 5252085379113)]⟩
private def e45 := CompactRay.narrowSlope p45 u0p62 u0p100
private def p46 : CornerPoint qLo qHi := ⟨u0p385,u0p415,![(cp (15888103/16777216) 9173161626256 9179924173639),(cp (15569177/16777216) 8883032411244 8892021008392),(cp (11374873/16777216) 5401328433677 5429811491091),(cp (9277721/16777216) 3910417126292 3941895224037)]⟩
private def e46 := CompactRay.plain p46
private def p47 : CornerPoint qLo qHi := ⟨u0p385,u0p163,![(cp (32863029/33554432) 9675385797321 9678112564510),(cp (32148683/33554432) 9344170820782 9349584699903),(cp (21662923/33554432) 4998101618733 5027788180569),(cp (19565771/33554432) 4253220491004 4284382730304)]⟩
private def e47 := CompactRay.narrowSlope p47 u0p88 u0p17
private def g15c : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) u0p481.cert.values.hi
private theorem g15 : MomentBlendGap q ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (g15c:ℝ) :=
  momentBlendGap_rational_separated u0p481 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p48 : CornerPoint qLo qHi := ⟨u0p122,u0p292,![(cp (32926657/33554432) 9705093821323 9707574828062),(cp (33133631/33554432) 9801962619925 9803636939886),(cp (17404991/33554432) 3533174519979 3564702489429),(cp (16356415/33554432) 3201797018046 3233085707890)]⟩
private def e48 := CompactRay.narrowSlope p48 u0p4 u0p66
private def p49 : CornerPoint qLo qHi := ⟨u0p385,u0p292,![(cp (8331111/8388608) 9891581864232 9892502648278),(cp (8183961/8388608) 9616103715561 9619318584315),(cp (5300377/8388608) 4830423411997 4860530110953),(cp (5038233/8388608) 4457289416472 4488150420055)]⟩
private def e49 := CompactRay.narrowSlope p49 u0p88 u0p66
private def g16c : ℚ := cornerBlendUpper qHi (15/16:ℚ) (31/32:ℚ) u0p466.cert.values.hi
private theorem g16 : MomentBlendGap q ((15/16:ℚ):ℝ) ((31/32:ℚ):ℝ) (g16c:ℝ) :=
  momentBlendGap_rational_separated u0p466 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p50 : CornerPoint qLo qHi := ⟨u0p454,u0p292,![(cp (16575567/16777216) 9810170718915 9811776311258),(cp (16454577/16777216) 9696918288803 9699467004764),(cp (9638833/16777216) 4154385113609 4185663475758),(cp (9114545/16777216) 3801971581392 3833497225345)]⟩
private def e50 := CompactRay.narrowSlope p50 u0p114 u0p66
private def v250 := cp (147549/262144) 4021495363551 4052898154831
private def p51 : CornerPoint qLo qHi := ⟨u0p454,u0p217,![(cp (262051/262144) 9994377662007 9994425657538),(cp (262237/262144) 10005575472629 10005623504891),v250,v250]⟩
private def e51 := CompactRay.narrowSlope p51 u0p114 u0p39
private def g17c : ℚ := cornerBlendUpper qHi (1/2:ℚ) (9/16:ℚ) u0p481.cert.values.hi
private theorem g17 : MomentBlendGap q ((1/2:ℚ):ℝ) ((9/16:ℚ):ℝ) (g17c:ℝ) :=
  momentBlendGap_rational_separated u0p481 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def g18c : ℚ := cornerBlendUpper qHi (31/32:ℚ) (1:ℚ) u0p492.cert.values.hi
private theorem g18 : MomentBlendGap q ((31/32:ℚ):ℝ) ((1:ℚ):ℝ) (g18c:ℝ) :=
  momentBlendGap_rational_separated u0p492 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p52 : CornerPoint qLo qHi := ⟨u0p454,u0p405,![(cp (33380187/33554432) 9917819490516 9918518359733),(cp (33204389/33554432) 9835160446231 9836556438098),(cp (19048613/33554432) 4076421333191 4107777168096),(cp (18524325/33554432) 3900028565687 3931512341235)]⟩
private def e52 := CompactRay.narrowSlope p52 u0p114 u0p96
private def p53 : CornerPoint qLo qHi := ⟨u0p385,u0p405,![(cp (33528881/33554432) 9987933529496 9988036502934),(cp (33055695/33554432) 9765445027738 9767424408716),(cp (20997071/33554432) 4756808001733 4787083589660),(cp (20472783/33554432) 4569932948257 4600593313724)]⟩
private def e53 := CompactRay.narrowSlope p53 u0p88 u0p96
private def g19c : ℚ := cornerBlendUpper qHi (9/16:ℚ) (5/8:ℚ) u0p476.cert.values.hi
private theorem g19 : MomentBlendGap q ((9/16:ℚ):ℝ) ((5/8:ℚ):ℝ) (g19c:ℝ) :=
  momentBlendGap_rational_separated u0p476 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def g20c : ℚ := cornerBlendUpper qHi (31/32:ℚ) (63/64:ℚ) u0p492.cert.values.hi
private theorem g20 : MomentBlendGap q ((31/32:ℚ):ℝ) ((63/64:ℚ):ℝ) (g20c:ℝ) :=
  momentBlendGap_rational_separated u0p492 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def v275 := cp (20981701/33554432) 4751290318508 4781578175984
private def p54 : CornerPoint qLo qHi := ⟨u0p385,u0p217,![(cp (33544251/33554432) 9995191374079 9995232424950),(cp (33564613/33554432) 10004768401730 10004809479469),v275,v275]⟩
private def e54 := CompactRay.narrowSlope p54 u0p88 u0p39
private def g21c : ℚ := cornerBlendUpper qHi (63/64:ℚ) (1:ℚ) u0p528.cert.values.hi
private theorem g21 : MomentBlendGap q ((63/64:ℚ):ℝ) ((1:ℚ):ℝ) (g21c:ℝ) :=
  momentBlendGap_rational_separated u0p528 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p55 : CornerPoint qLo qHi := ⟨u0p283,u0p163,![(cp (33187549/33554432) 9827255796975 9828718147014),(cp (31824163/33554432) 9195113905808 9201704826473),(cp (25532707/33554432) 6485439267117 6509464134019),(cp (23435555/33554432) 5661669672238 5689238279837)]⟩
private def e55 := CompactRay.narrowSlope p55 u0p62 u0p17
private def g22c : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) u0p534.cert.values.hi
private theorem g22 : MomentBlendGap q ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (g22c:ℝ) :=
  momentBlendGap_rational_separated u0p534 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p56 : CornerPoint qLo qHi := ⟨u0p136,u0p163,![(cp (33027925/33554432) 9752445311246 9754533010521),(cp (31983787/33554432) 9268321059239 9274336430406),(cp (23595179/33554432) 5722911757602 5750250276206),(cp (21498027/33554432) 4937936032794 4967778943435)]⟩
private def e56 := CompactRay.narrowSlope p56 u0p9 u0p17
private def p57 : CornerPoint qLo qHi := ⟨u0p136,u0p292,![(cp (33491657/33554432) 9970364104488 9970616792026),(cp (32568631/33554432) 9538369028501 9542219235937),(cp (23131447/33554432) 5545668679553 5573657609434),(cp (22082871/33554432) 5152538659109 5181795833987)]⟩
private def e57 := CompactRay.narrowSlope p57 u0p9 u0p66
private def g23c : ℚ := cornerBlendUpper qHi (5/8:ℚ) (11/16:ℚ) u0p534.cert.values.hi
private theorem g23 : MomentBlendGap q ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (g23c:ℝ) :=
  momentBlendGap_rational_separated u0p534 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p58 : CornerPoint qLo qHi := ⟨u0p283,u0p292,![(cp (8379613/8388608) 9983009975223 9983154930085),(cp (8135459/8388608) 9525934112937 9529885456372),(cp (6300451/8388608) 6352727352955 6377386398758),(cp (6038307/8388608) 5938919487016 5965402343548)]⟩
private def e58 := CompactRay.narrowSlope p58 u0p62 u0p66
private def g24c : ℚ := cornerBlendUpper qHi (11/16:ℚ) (3/4:ℚ) u0p464.cert.values.hi
private theorem g24 : MomentBlendGap q ((11/16:ℚ):ℝ) ((3/4:ℚ):ℝ) (g24c:ℝ) :=
  momentBlendGap_rational_separated u0p464 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p59 : CornerPoint qLo qHi := ⟨u0p136,u0p405,![(cp (33530955/33554432) 9988912776349 9989007397642),(cp (33053621/33554432) 9764473924236 9766461401863),(cp (23092149/33554432) 5530743325072 5558784846008),(cp (22567861/33554432) 5333043948713 5361749382589)]⟩
private def e59 := CompactRay.narrowSlope p59 u0p9 u0p96
private def v325 := cp (23077143/33554432) 5525047973637 5553109472451
private def p60 : CornerPoint qLo qHi := ⟨u0p136,u0p217,![(cp (33545961/33554432) 9995998970883 9996033128731),(cp (33562903/33554432) 10003967443572 10004001620020),v325,v325]⟩
private def e60 := CompactRay.narrowSlope p60 u0p9 u0p39
private def v331 := cp (25152041/33554432) 6332857110126 6357609092060
private def p61 : CornerPoint qLo qHi := ⟨u0p283,u0p217,![(cp (33568215/33554432) 10006455642515 10006511259840),(cp (33540649/33554432) 9993490304513 9993545872595),v331,v331]⟩
private def e61 := CompactRay.narrowSlope p61 u0p62 u0p39
private def p62 : CornerPoint qLo qHi := ⟨u0p415,u0p283,![(cp (31444967/33554432) 9022066863313 9029998563660),(cp (27275289/33554432) 7200857773083 7221077785250),(cp (31469593/33554432) 9033268132136 9041113889861),(cp (23080985/33554432) 5526505953449 5554562342788)]⟩
private def e62 := CompactRay.plain p62
private def v340 := cp (30363895/33554432) 8535415285316 8546965011659
private def p63 : CornerPoint qLo qHi := ⟨u0p415,u0p415,![(cp (32550665/33554432) 9530030778299 9533948817799),v340,v340,(cp (26169591/33554432) 6743705748371 6766430725947)]⟩
private def e63 := CompactRay.narrowSlope p63 u0p100 u0p100
private def v346 := cp (14772763/16777216) 8173684683268 8187771988287
private def p64 : CornerPoint qLo qHi := ⟨u0p217,u0p415,![(cp (16684517/16777216) 9912567841622 9913311175775),v346,(cp (16869915/16777216) 10086962961177 10087715204998),v346]⟩
private def e64 := CompactRay.narrowSlope p64 u0p39 u0p100
private def p65 : CornerPoint qLo qHi := ⟨u0p415,u0p163,![(cp (16746501/16777216) 9970998734725 9971246018958),(cp (15759355/16777216) 9055624578196 9063298452600),(cp (14710779/16777216) 8119394521516 8133851105658),(cp (13662203/16777216) 7221421144545 7241522566801)]⟩
private def e65 := CompactRay.narrowSlope p65 u0p100 u0p17
private def p66 : CornerPoint qLo qHi := ⟨u0p283,u0p402,![(cp (8355153/8388608) 9936863142326 9937400574361),(cp (8028847/8388608) 9328837225276 9334373122497),(cp (6324911/8388608) 6391861566913 6416336033054),(cp (5931695/8388608) 5773585070328 5800728989803)]⟩
private def e66 := CompactRay.narrowSlope p66 u0p62 u0p94
private def p67 : CornerPoint qLo qHi := ⟨u0p145,u0p163,![(cp (33342427/33554432) 9900043464569 9900892745670),(cp (31669285/33554432) 9124288379819 9131431426612),(cp (27474981/33554432) 7284595772047 7304329759881),(cp (25377829/33554432) 6423197857399 6447523054758)]⟩
private def e67 := CompactRay.narrowSlope p67 u0p12 u0p17
private def p68 : CornerPoint qLo qHi := ⟨u0p145,u0p402,![(cp (33506659/33554432) 9977443552988 9977635946023),(cp (32029341/33554432) 9289252423591 9295102331602),(cp (27310749/33554432) 7215701319459 7235835778177),(cp (25737885/33554432) 6568235530036 6591853025361)]⟩
private def e68 := CompactRay.narrowSlope p68 u0p12 u0p94
private def g25c : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) u0p513.cert.values.hi
private theorem g25 : MomentBlendGap q ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (g25c:ℝ) :=
  momentBlendGap_rational_separated u0p513 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def g26c : ℚ := cornerBlendUpper qHi (15/16:ℚ) (61/64:ℚ) u0p466.cert.values.hi
private theorem g26 : MomentBlendGap q ((15/16:ℚ):ℝ) ((61/64:ℚ):ℝ) (g26c:ℝ) :=
  momentBlendGap_rational_separated u0p466 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p69 : CornerPoint qLo qHi := ⟨u0p145,u0p292,![(cp (16760381/16777216) 9984100454149 9984236112651),(cp (16269763/16777216) 9524862377784 9528822431453),(cp (13648323/16777216) 7209796456381 7229964979920),(cp (13124035/16777216) 6775787253021 6798344826069)]⟩
private def e69 := CompactRay.narrowSlope p69 u0p12 u0p66
private def g27c : ℚ := cornerBlendUpper qHi (61/64:ℚ) (31/32:ℚ) u0p527.cert.values.hi
private theorem g27 : MomentBlendGap q ((61/64:ℚ):ℝ) ((31/32:ℚ):ℝ) (g27c:ℝ) :=
  momentBlendGap_rational_separated u0p527 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def v398 := cp (3402055/4194304) 7176248503792 7196609783296
private def p70 : CornerPoint qLo qHi := ⟨u0p145,u0p217,![(cp (4200121/4194304) 10021802476451 10021990456603),(cp (4188487/4194304) 9978027376437 9978214795244),v398,v398]⟩
private def e70 := CompactRay.narrowSlope p70 u0p12 u0p39
private def p71 : CornerPoint qLo qHi := ⟨u0p415,u0p402,![(cp (33509203/33554432) 9978644251289 9978826413954),(cp (32026797/33554432) 9288083035221 9293942197833),(cp (29405357/33554432) 8112309375013 8126813925317),(cp (27832493/33554432) 7435403793410 7454241928245)]⟩
private def e71 := CompactRay.narrowSlope p71 u0p100 u0p94
private def g28c : ℚ := cornerBlendUpper qHi (13/16:ℚ) (7/8:ℚ) u0p465.cert.values.hi
private theorem g28 : MomentBlendGap q ((13/16:ℚ):ℝ) ((7/8:ℚ):ℝ) (g28c:ℝ) :=
  momentBlendGap_rational_separated u0p465 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p72 : CornerPoint qLo qHi := ⟨u0p415,u0p292,![(cp (33523025/33554432) 9985168788469 9985295338416),(cp (32537263/33554432) 9523812491654 9527781076994),(cp (29391535/33554432) 8106266435970 8120811855266),(cp (28342959/33554432) 7652701868162 7670203654195)]⟩
private def e72 := CompactRay.narrowSlope p72 u0p100 u0p66
private def v420 := cp (29311945/33554432) 8071502265704 8086282055493
private def p73 : CornerPoint qLo qHi := ⟨u0p415,u0p217,![(cp (33602615/33554432) 10022574425037 10022769068459),(cp (33506249/33554432) 9977250049210 9977444090851),v420,v420]⟩
private def e73 := CompactRay.narrowSlope p73 u0p100 u0p39
private def p74 : CornerPoint qLo qHi := ⟨u0p415,u0p276,![(cp (33022285/33554432) 9749805890431 9751915564393),(cp (30940851/33554432) 8793896820049 8803553314853),(cp (29892275/33554432) 8326246608676 8339279888669),(cp (26746547/33554432) 6980868457450 7002325667323)]⟩
private def e74 := CompactRay.narrowSlope p74 u0p100 u0p57
private def p75 : CornerPoint qLo qHi := ⟨u0p163,u0p415,![(cp (8272809/8388608) 9782091833538 9783932293420),(cp (7455831/8388608) 8295826786469 8309072137997),(cp (7980119/8388608) 9239259576428 9245504015440),(cp (6931543/8388608) 7390435673103 7409543675225)]⟩
private def e75 := CompactRay.narrowSlope p75 u0p17 u0p100
private def p76 : CornerPoint qLo qHi := ⟨u0p163,u0p276,![(cp (8330471/8388608) 9890377516120 9891308472272),(cp (7660313/8388608) 8659318500582 8669968863924),(cp (7922457/8388608) 9133671039914 9140741210295),(cp (7136025/8388608) 7738957771772 7755914496356)]⟩
private def e76 := CompactRay.narrowSlope p76 u0p17 u0p57
private def g29c : ℚ := cornerBlendUpper qHi (7/8:ℚ) (29/32:ℚ) u0p535.cert.values.hi
private theorem g29 : MomentBlendGap q ((7/8:ℚ):ℝ) ((29/32:ℚ):ℝ) (g29c:ℝ) :=
  momentBlendGap_rational_separated u0p535 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def v451 := cp (15756729/16777216) 9053233066456 9060925349906
private def p77 : CornerPoint qLo qHi := ⟨u0p163,u0p163,![(cp (16749127/16777216) 9973477002400 9973703183137),v451,v451,(cp (14708153/16777216) 8117097426229 8131569567363)]⟩
private def e77 := CompactRay.narrowSlope p77 u0p17 u0p17
private def g30c : ℚ := cornerBlendUpper qHi (29/32:ℚ) (15/16:ℚ) u0p491.cert.values.hi
private theorem g30 : MomentBlendGap q ((29/32:ℚ):ℝ) ((15/16:ℚ):ℝ) (g30c:ℝ) :=
  momentBlendGap_rational_separated u0p491 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def v457 := cp (30548417/33554432) 8617773118085 8628726727954
private def p78 : CornerPoint qLo qHi := ⟨u0p217,u0p276,![(cp (33414719/33554432) 9934086193071 9934647185167),v457,(cp (33694145/33554432) 10065508494120 10066074545921),v457]⟩
private def e78 := CompactRay.narrowSlope p78 u0p39 u0p57
private def v463 := cp (1964683/2097152) 9017502041945 9025468732456
private def p79 : CornerPoint qLo qHi := ⟨u0p217,u0p163,![(cp (2098549/2097152) 10010469930146 10010560150022),v463,(cp (2095755/2097152) 9989443964127 9989534054499),v463]⟩
private def e79 := CompactRay.narrowSlope p79 u0p39 u0p17
private def p80 : CornerPoint qLo qHi := ⟨u0p163,u0p292,![(cp (33539377/33554432) 9992889619192 9992950313037),(cp (32520911/33554432) 9516227487161 9520257681259),(cp (31472335/33554432) 9034515662959 9042351841619),(cp (30423759/33554432) 8562102434977 8573459730987)]⟩
private def e80 := CompactRay.narrowSlope p80 u0p17 u0p66
private def v478 := cp (15703703/16777216) 9004991920603 9013054403019
private def p81 : CornerPoint qLo qHi := ⟨u0p163,u0p217,![(cp (16802153/16777216) 10023367018910 10023568504345),(cp (16752279/16777216) 9976451978755 9976652819427),v478,v478]⟩
private def e81 := CompactRay.narrowSlope p81 u0p17 u0p39
private def p82 : CornerPoint qLo qHi := ⟨u0p163,u0p402,![(cp (33511687/33554432) 9979816682686 9979988854646),(cp (32024313/33554432) 9286941279193 9292809476519),(cp (31500025/33554432) 9047117376018 9054856711627),(cp (29927161/33554432) 8341653274500 8354578787328)]⟩
private def e82 := CompactRay.narrowSlope p82 u0p17 u0p94
private def v491 := cp (15979517/16777216) 9256954744161 9263059798726
private def p83 : CornerPoint qLo qHi := ⟨u0p217,u0p402,![(cp (16788483/16777216) 10010555197360 10010646152378),v491,(cp (16765949/16777216) 9989358029042 9989448852438),v491]⟩
private def e83 := CompactRay.narrowSlope p83 u0p39 u0p94
private def p84 : CornerPoint qLo qHi := ⟨u0p292,u0p402,![(cp (33511295/33554432) 9979631657928 9979805406627),(cp (32024705/33554432) 9287121456251 9292988227915),(cp (32548993/33554432) 9529254918629 9533179266643),(cp (30976129/33554432) 8809793881031 8819331817135)]⟩
private def e84 := CompactRay.narrowSlope p84 u0p66 u0p94
private def v505 := cp (16233649/16777216) 9491374321826 9495606025335
private def p85 : CornerPoint qLo qHi := ⟨u0p292,u0p292,![(cp (16796495/16777216) 10018063495408 10018219208908),v505,v505,(cp (15709361/16777216) 9010134830914 9018157951096)]⟩
private def e85 := CompactRay.narrowSlope p85 u0p66 u0p66
private def v511 := cp (16200569/16777216) 9460737870982 9465217216094
private def p86 : CornerPoint qLo qHi := ⟨u0p217,u0p292,![(cp (16829575/16777216) 10049085474596 10049509268055),v511,(cp (16724857/16777216) 9950581032438 9951001983437),v511]⟩
private def e86 := CompactRay.narrowSlope p86 u0p39 u0p66
private def p87 : CornerPoint qLo qHi := ⟨u0p163,u0p405,![(cp (33613095/33554432) 10027486905516 10027723964360),(cp (32971481/33554432) 9726042399538 9728349645474),(cp (31398617/33554432) 9000998232302 9009091263996),(cp (30874329/33554432) 8763949350124 8773828528230)]⟩
private def e87 := CompactRay.narrowSlope p87 u0p17 u0p96
private def p88 : CornerPoint qLo qHi := ⟨u0p292,u0p405,![(cp (16863263/16777216) 10080713458130 10081411424849),(cp (16429025/16777216) 9673062511868 9675808465965),(cp (16166881/16777216) 9429575917917 9434306290321),(cp (15904737/16777216) 9188387970153 9195031522574)]⟩
private def e88 := CompactRay.narrowSlope p88 u0p66 u0p96
private def v534 := cp (32200667/33554432) 9368129979715 9373352775653
private def p89 : CornerPoint qLo qHi := ⟨u0p292,u0p217,![(cp (33859621/33554432) 10143297724976 10144540753479),(cp (33249243/33554432) 9856226231300 9857445116935),v534,v534]⟩
private def e89 := CompactRay.narrowSlope p89 u0p66 u0p39
private def v539 := cp (8245213/8388608) 9730424060111 9732694913429
private def p90 : CornerPoint qLo qHi := ⟨u0p217,u0p217,![(cp (8532003/8388608) 10269929010787 10272285142248),v539,v539,v539]⟩
private def e90 := CompactRay.narrowSlope p90 u0p39 u0p39
private theorem f1 : AdaptiveCornerCheck 2 rayProfiles q b1 :=
  adaptiveCornerCheck_split _ true (adaptiveCornerCheck_split _ false (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (968639/8388608) (8773533/16777216) (8773533/16777216) (-2258351/8388608) (CompactRay.plain p0) (CompactRay.plain p1) (CompactRay.plain p2) (CompactRay.plain p3) ![u0p484,u0p489,u0p530,u0p478] g0 g1) (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-828347/8388608) (11698853/16777216) (10570519/16777216) (-5183671/8388608) (CompactRay.plain p2) (CompactRay.plain p3) (CompactRay.plain p4) (CompactRay.plain p5) ![u0p513,u0p476,u0p515,u0p487] g2 g1)) (adaptiveCornerCheck_split _ true (adaptiveCornerCheck_split _ false (adaptiveCornerCheck_split _ false (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (1226157/4194304) (-354139/1048576) (8773533/16777216) (489093/524288) (CompactRay.plain p1) (CompactRay.plain p6) (CompactRay.plain p7) (CompactRay.plain p8) ![u0p484,u0p535,u0p466,u0p516] g3 g3) (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (91301/1048576) (-4408637/4194304) (5882807/8388608) (1839139/1048576) (CompactRay.plain p6) (CompactRay.plain p9) (CompactRay.plain p8) (CompactRay.plain p10) ![u0p464,u0p535,u0p465,u0p473] g3 g4)) (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-128759/2097152) (-1337827/4194304) (1282151/2097152) (899457/1048576) (CompactRay.plain p7) (CompactRay.plain p8) (CompactRay.plain p3) (CompactRay.plain p11) ![u0p486,u0p465,u0p467,u0p473] g4 g3) (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-45019/65536) (-6092653/4194304) (7506017/8388608) (3523155/1048576) (CompactRay.plain p8) (CompactRay.plain p10) (CompactRay.plain p11) (CompactRay.plain p12) ![u0p464,u0p490,u0p466,u0p482] g4 g4))) (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-828347/8388608) (-405469/4194304) (10570519/16777216) (216639/524288) (CompactRay.plain p3) (CompactRay.plain p11) (CompactRay.plain p5) (CompactRay.plain p13) ![u0p490,u0p464,u0p498,u0p475] g2 g3) (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-614999/8388608) (300449/4194304) (9864601/16777216) (81651/262144) (CompactRay.plain p11) (CompactRay.plain p12) (CompactRay.plain p13) (CompactRay.plain p14) ![u0p491,u0p490,u0p468,u0p534] g2 g4))) (adaptiveCornerCheck_split _ false (adaptiveCornerCheck_split _ false (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (3350889/2097152) (-696441/4194304) (2170611/8388608) (-332287/262144) (CompactRay.plain p9) (CompactRay.plain p15) (CompactRay.plain p10) (CompactRay.plain p16) ![u0p535,u0p492,u0p486,u0p473] g3 g5) (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (791721/2097152) (-6713/131072) (2896347/16777216) (94241/262144) e17 e18 e19 e20 ![u0p466,u0p493,u0p483,u0p510] g3 g6) (adaptiveCornerCheck_split _ false (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (4099/16384) (-2541/524288) (2215639/16777216) (113843/262144) (CompactRay.plain p21) (CompactRay.plain p22) (CompactRay.plain p23) (CompactRay.plain p24) ![u0p492,u0p494,u0p516,u0p473] g7 g8) (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (1559823/2097152) (100619/2097152) (147561/2097152) (765/65536) (CompactRay.plain p23) (CompactRay.plain p24) (CompactRay.plain p25) (CompactRay.plain p26) ![u0p478,u0p467,u0p482,u0p511] g9 g8)))) (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (2762085/2097152) (-1346051/4194304) (2759415/8388608) (-339769/524288) (CompactRay.plain p10) (CompactRay.plain p16) (CompactRay.plain p12) (CompactRay.plain p27) ![u0p535,u0p491,u0p490,u0p483] g4 g5) (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (1038333/1048576) (96185/1048576) (326457/16777216) (-1739/8192) e19 e28 e29 e30 ![u0p466,u0p492,u0p487,u0p484] g4 g6) (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (107235/131072) (54453/1048576) (910705/16777216) (-2045/131072) e28 e31 e30 e32 ![u0p492,u0p478,u0p486,u0p481] g4 g10) (adaptiveCornerCheck_split _ false (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (1712239/2097152) (31571/524288) (25861/524288) (-3383/131072) e33 e34 e35 e36 ![u0p478,u0p493,u0p475,u0p483] g11 g12) (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (1764701/2097152) (32099/524288) (335083/8388608) (-3735/131072) e35 e36 e32 e37 ![u0p478,u0p493,u0p476,u0p485] g13 g12)))))) (adaptiveCornerCheck_split _ true (adaptiveCornerCheck_split _ false (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-3761563/2097152) (-10427343/4194304) (15806711/8388608) (965277/262144) (CompactRay.plain p12) (CompactRay.plain p27) (CompactRay.plain p38) (CompactRay.plain p39) ![u0p491,u0p491,u0p492,u0p534] g5 g5) (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-800781/4194304) (-783681/4194304) (11446387/16777216) (323277/524288) e40 e41 e42 e43 ![u0p492,u0p535,u0p536,u0p465] g14 g5)) (adaptiveCornerCheck_split _ false (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (4113599/2097152) (679389/1048576) (-7821275/16777216) (-173625/131072) e29 e44 e41 e45 ![u0p492,u0p492,u0p535,u0p464] g5 g6) (adaptiveCornerCheck_split _ false (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (2928547/2097152) (384353/1048576) (-3940443/16777216) (-10565/16384) e44 e32 e46 e47 ![u0p478,u0p478,u0p464,u0p486] g15 g10) (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (502207/2097152) (-130217/524288) (2865681/8388608) (19309/32768) e32 e48 e47 e49 ![u0p478,u0p478,u0p487,u0p534] g15 g16) (adaptiveCornerCheck_split _ false (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-1260261/524288) (-838125/524288) (13940589/8388608) (107891/32768) e48 e37 e50 e51 ![u0p478,u0p493,u0p486,u0p486] g17 g18) (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-325463/524288) (-188453/262144) (6561443/8388608) (3077/2048) e50 e52 e49 e53 ![u0p478,u0p478,u0p487,u0p534] g19 g20) (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-8359291/1048576) (-152867/32768) (78295315/16777216) (146971/16384) e52 e51 e53 e54 ![u0p478,u0p493,u0p487,u0p487] g19 g21))))) (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-510383/2097152) (-199813/262144) (13254207/16777216) (152201/131072) e46 e47 e45 e55 ![u0p478,u0p492,u0p465,u0p488] g22 g10) (adaptiveCornerCheck_split _ true (adaptiveCornerCheck_split _ false (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (476595/524288) (86043/524288) (-1289503/16777216) (-2317/32768) e47 e49 e56 e57 ![u0p478,u0p478,u0p488,u0p464] g23 g16) (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-1547959/524288) (-1400563/524288) (43250685/16777216) (132829/32768) e56 e57 e55 e58 ![u0p478,u0p478,u0p489,u0p513] g24 g16)) (adaptiveCornerCheck_split _ false (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-9357255/1048576) (-1593683/262144) (1565409/262144) (165139/16384) e49 e53 e57 e59 ![u0p478,u0p478,u0p488,u0p464] g23 g20) (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (511785/524288) (121567/131072) (-15533295/16777216) (91/4096) e53 e54 e59 e60 ![u0p478,u0p493,u0p488,u0p488] g23 g21)) (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (440505/524288) (420033/524288) (-13187791/16777216) (4541/32768) e57 e60 e58 e61 ![u0p493,u0p493,u0p489,u0p513] g24 g18)))))) (adaptiveCornerCheck_split _ true (adaptiveCornerCheck_split _ false (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-5106909/1048576) (-5510889/1048576) (78143227/16777216) (107261/16384) e41 e45 e62 e63 ![u0p478,u0p466,u0p492,u0p489] g6 g6) (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-283197/2097152) (-285263/1048576) (539305/1048576) (55785/65536) e62 e63 e43 e64 ![u0p478,u0p491,u0p467,u0p491] g8 g6)) (adaptiveCornerCheck_split _ false (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (59607/65536) (40061/262144) (-1252635/16777216) (-7715/131072) e45 e55 e63 e65 ![u0p478,u0p492,u0p491,u0p490] g6 g10) (adaptiveCornerCheck_split _ false (adaptiveCornerCheck_split _ true (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-1618081/524288) (-796891/262144) (48990303/16777216) (68831/16384) e55 e66 e67 e68 ![u0p478,u0p492,u0p490,u0p489] g25 g26) (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-1036357/262144) (-210135/65536) (12913223/4194304) (83737/16384) e66 e58 e68 e69 ![u0p478,u0p478,u0p490,u0p465] g25 g27)) (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (1989999/1048576) (839841/524288) (-26495659/16777216) (-30443/32768) e58 e61 e69 e70 ![u0p493,u0p478,u0p490,u0p465] g25 g18)) (adaptiveCornerCheck_split _ true (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-7983859/1048576) (-1826491/262144) (27677591/4194304) (148031/16384) e67 e68 e65 e71 ![u0p478,u0p492,u0p491,u0p490] g28 g26) (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (1028891/1048576) (61097/65536) (-15613255/16777216) (281/16384) e68 e69 e71 e72 ![u0p478,u0p478,u0p491,u0p535] g28 g27)) (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (1027217/1048576) (218037/262144) (-13979493/16777216) (77/4096) e69 e70 e72 e73 ![u0p493,u0p478,u0p491,u0p535] g28 g18)))) (adaptiveCornerCheck_split _ true (adaptiveCornerCheck_split _ false (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-6239211/1048576) (-830235/131072) (99460929/16777216) (60243/8192) e63 e74 e75 e76 ![u0p478,u0p466,u0p492,u0p535] g10 g29) (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-3893543/524288) (-4067287/524288) (3784531/524288) (294347/32768) e74 e65 e76 e77 ![u0p478,u0p492,u0p492,u0p491] g10 g30)) (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-2204093/524288) (-2480805/524288) (35997777/8388608) (184963/32768) e75 e76 e64 e78 ![u0p478,u0p466,u0p493,u0p466] g12 g29) (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (16903/32768) (133343/524288) (-1907369/8388608) (14305/32768) e76 e77 e78 e79 ![u0p493,u0p492,u0p493,u0p466] g12 g30))) (adaptiveCornerCheck_split _ false (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (344081/262144) (649665/524288) (-1275223/1048576) (-2775/8192) e65 e72 e77 e80 ![u0p478,u0p478,u0p492,u0p466] g10 g16) (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (577733/1048576) (59861/131072) (-7686717/16777216) (14661/32768) e72 e73 e80 e81 ![u0p493,u0p478,u0p492,u0p466] g10 g18)) (adaptiveCornerCheck_split _ true (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (87493/524288) (24973/131072) (-351401/2097152) (13251/16384) e77 e82 e79 e83 ![u0p493,u0p492,u0p478,u0p492] g12 g26) (adaptiveCornerCheck_split _ false (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (3818985/524288) (463651/65536) (-113886291/16777216) (-54005/8192) e82 e80 e84 e85 ![u0p493,u0p478,u0p478,u0p466] g16 g27) (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (244223/262144) (24451/32768) (-5319791/8388608) (-489/8192) e84 e85 e83 e86 ![u0p493,u0p492,u0p478,u0p492] g18 g27))) (adaptiveCornerCheck_split _ false (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (4179391/524288) (991483/131072) (-121844735/16777216) (-29909/4096) e80 e87 e85 e88 ![u0p493,u0p478,u0p492,u0p492] g16 g20) (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (9349549/524288) (4527453/262144) (-35268427/2097152) (-35471/2048) e87 e81 e88 e89 ![u0p493,u0p478,u0p492,u0p492] g16 g21)) (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (6727289/524288) (3263409/262144) (-50210811/4194304) (-202231/16384) e85 e89 e86 e90 ![u0p493,u0p478,u0p478,u0p478] g18 g18)))))))))))
def weights : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (17/100:ℚ), (17/100:ℚ), (17/100:ℚ)], ![(49/100:ℚ), (61/240:ℚ), (61/240:ℚ), (1/600:ℚ)], ![(49/100:ℚ), (221/500:ℚ), (17/500:ℚ), (17/500:ℚ)], ![(49/100:ℚ), (221/500:ℚ), (199/3000:ℚ), (1/600:ℚ)], ![(99/200:ℚ), (101/600:ℚ), (101/600:ℚ), (101/600:ℚ)], ![(99/200:ℚ), (151/600:ℚ), (151/600:ℚ), (1/600:ℚ)], ![(99/200:ℚ), (221/500:ℚ), (63/2000:ℚ), (63/2000:ℚ)], ![(99/200:ℚ), (221/500:ℚ), (23/375:ℚ), (1/600:ℚ)]]
def coeffs : Fin 8 → Fin 3 → ℚ := ![![(3355447011/10000000000:ℚ), (1635076733/5000000000:ℚ), (3374399523/10000000000:ℚ)], ![(511148857/2000000000:ℚ), (1276497479/5000000000:ℚ), (4891260757/10000000000:ℚ)], ![(676231427/10000000000:ℚ), (4700113057/10000000000:ℚ), (1155913879/2500000000:ℚ)], ![(169908491/2500000000:ℚ), (4432467417/10000000000:ℚ), (4887898619/10000000000:ℚ)], ![(332252573/1000000000:ℚ), (413991801/1250000000:ℚ), (1682769931/5000000000:ℚ)], ![(1265670457/5000000000:ℚ), (1266248961/5000000000:ℚ), (1234040291/2500000000:ℚ)], ![(313487981/5000000000:ℚ), (4686930403/10000000000:ℚ), (937218727/2000000000:ℚ)], ![(15742863/250000000:ℚ), (2217532721/5000000000:ℚ), (2467610019/5000000000:ℚ)]]
omit qRange in
theorem verified (x y : ℝ) (band : ((11/7:ℚ):ℝ)≤q ∧ q≤((301994/190537:ℚ):ℝ)) (hx : ((0:ℚ):ℝ)≤x ∧ x≤((1:ℚ):ℝ)) (hy : ((-1:ℚ):ℝ)≤y ∧ y≤((1:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 8, RayBudget q (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 2 x y) h := by
  letI : Fact ((qLo:ℝ)≤q ∧ q≤(qHi:ℝ)) := ⟨band⟩
  have hX : b1.horizontal.Contains x := hx
  have hY : b1.vertical.Contains y := hy
  obtain ⟨h,H⟩ := f1 (q:=q) x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv
end HlawkaCommonEdge1Chart2Piece1
end

section
open HlawkaSchatten.Threshold
namespace HlawkaCommonEdge1Chart2

theorem verified {q : ℝ} (x y : ℝ) (band : ((11/7:ℚ):ℝ)≤q ∧ q≤((301994/190537:ℚ):ℝ)) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 8, RayBudget q (fun i => (HlawkaCommonEdge1Chart2Piece0.weights j i:ℝ)) (fun k => (HlawkaCommonEdge1Chart2Piece0.coeffs j k:ℝ)) (rayPoint 2 x y) h := by
  have xBounds := abs_le.mp hx
  have yBounds := abs_le.mp hy
  rcases le_or_gt x (0:ℝ) with sideRoot | sideRoot
  · apply HlawkaCommonEdge1Chart2Piece0.verified x y band
    · constructor
      · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using xBounds.1
      · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using sideRoot
    · constructor
      · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using yBounds.1
      · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using yBounds.2
  · apply HlawkaCommonEdge1Chart2Piece1.verified x y band
    · constructor
      · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using sideRoot.le
      · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using xBounds.2
    · constructor
      · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using yBounds.1
      · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using yBounds.2

end HlawkaCommonEdge1Chart2
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
namespace HlawkaCommonEdge1

def low : Fin 4 → ℚ := ![(49/100:ℚ), (0:ℚ), (0:ℚ), (1/600:ℚ)]
def high : Fin 4 → ℚ := ![(99/200:ℚ), (221/500:ℚ), (1/2:ℚ), (1/4:ℚ)]
def profiles : Fin 8 → RayProfile := ![
  ⟨![(49/100:ℚ), (17/100:ℚ), (17/100:ℚ), (17/100:ℚ)],![(3355447011/10000000000:ℚ), (1635076733/5000000000:ℚ), (3374399523/10000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (61/240:ℚ), (61/240:ℚ), (1/600:ℚ)],![(511148857/2000000000:ℚ), (1276497479/5000000000:ℚ), (4891260757/10000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (221/500:ℚ), (17/500:ℚ), (17/500:ℚ)],![(676231427/10000000000:ℚ), (4700113057/10000000000:ℚ), (1155913879/2500000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (221/500:ℚ), (199/3000:ℚ), (1/600:ℚ)],![(169908491/2500000000:ℚ), (4432467417/10000000000:ℚ), (4887898619/10000000000:ℚ)]⟩,
  ⟨![(99/200:ℚ), (101/600:ℚ), (101/600:ℚ), (101/600:ℚ)],![(332252573/1000000000:ℚ), (413991801/1250000000:ℚ), (1682769931/5000000000:ℚ)]⟩,
  ⟨![(99/200:ℚ), (151/600:ℚ), (151/600:ℚ), (1/600:ℚ)],![(1265670457/5000000000:ℚ), (1266248961/5000000000:ℚ), (1234040291/2500000000:ℚ)]⟩,
  ⟨![(99/200:ℚ), (221/500:ℚ), (63/2000:ℚ), (63/2000:ℚ)],![(313487981/5000000000:ℚ), (4686930403/10000000000:ℚ), (937218727/2000000000:ℚ)]⟩,
  ⟨![(99/200:ℚ), (221/500:ℚ), (23/375:ℚ), (1/600:ℚ)],![(15742863/250000000:ℚ), (2217532721/5000000000:ℚ), (2467610019/5000000000:ℚ)]⟩]

private theorem cover : ∀ t ∈ boxWeightPatterns low high,
    let f := fun i => t i (Finset.mem_univ i)
    let w := optionWeight 1 f
    WeightOptionPins low high f w → rationalSortedWeightBox low high 1 w →
      ∃ j, (profiles j).weights=w := by decide +kernel

private theorem validCharts {q : ℝ} (band : ((11/7:ℚ):ℝ)≤q ∧ q≤((301994/190537:ℚ):ℝ))
    (main : Fin 3) (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h,(List.ofFn profiles).Forall (fun p => RayBudget q (fun i => (p.weights i:ℝ))
      (fun j => (p.coefficients j:ℝ)) (rayPoint main x y) h) := by
  fin_cases main
  · obtain ⟨h,H⟩ := HlawkaCommonEdge1Chart0.verified x y band hx hy
    refine ⟨h,List.forall_iff_forall_mem.mpr ?_⟩
    intro r hr
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
    have one := H j
    fin_cases j <;> exact one
  · obtain ⟨h,H⟩ := HlawkaCommonEdge1Chart1.verified x y band hx hy
    refine ⟨h,List.forall_iff_forall_mem.mpr ?_⟩
    intro r hr
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
    have one := H j
    fin_cases j <;> exact one
  · obtain ⟨h,H⟩ := HlawkaCommonEdge1Chart2.verified x y band hx hy
    refine ⟨h,List.forall_iff_forall_mem.mpr ?_⟩
    intro r hr
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
    have one := H j
    fin_cases j <;> exact one

theorem budget {q : ℝ} (band : ((11/7:ℚ):ℝ)≤q ∧ q≤((301994/190537:ℚ):ℝ)) (w : Fin 4 → ℝ)
    (hw : w∈sortedWeightBox (fun i => (low i:ℝ)) (fun i => (high i:ℝ)) ((1:ℚ):ℝ)) :
    ScalarBudget q w 1 := by
  obtain ⟨μ,hμ,hs,hMix⟩ := sortedWeightBox_profile_mix (fun i => (profiles i).weights)
    (boxWeightPatterns_complete (fun i => (profiles i).weights) cover) hw
  have hq : 0<q := (show (0:ℝ)<((11/7:ℚ):ℝ) by norm_num).trans_le band.1
  have hn : ∀ i j,0≤(profiles i).coefficients j := by decide +kernel
  have limit : ∀ i,(∑ j,(profiles i).coefficients j)≤1 := by decide +kernel
  have limit' (i : Fin 8) : (∑ j,((profiles i).coefficients j:ℝ))≤1 := by
    have cast : ((∑ j,(profiles i).coefficients j : ℚ):ℝ)≤((1:ℚ):ℝ) :=
      Rat.cast_le.mpr (limit i)
    simpa only [Rat.cast_sum,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using cast
  have H := combined_profile_mix hq profiles μ hμ hs hn limit' (validCharts band)
  exact (funext hMix).symm ▸ H

end HlawkaCommonEdge1
end
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open HlawkaSchatten.Threshold
open scoped BigOperators

private theorem boxEdge1 {q : ℝ}
    (band : (11/7:ℝ) ≤ q ∧ q ≤ 301994/190537)
    (w : Fin 4 → ℝ) (order : Antitone w) (total : (∑ i,w i)=1)
    (h0l : (49/100:ℝ) ≤ w 0) (h0r : w 0 ≤ (99/200:ℝ))
    (h1l : (0:ℝ) ≤ w 1) (h1r : w 1 ≤ (221/500:ℝ))
    (h2l : (0:ℝ) ≤ w 2) (h2r : w 2 ≤ (1/2:ℝ))
    (h3l : (1/600:ℝ) ≤ w 3) (h3r : w 3 ≤ (1/4:ℝ)) : ScalarBudget q w 1 := by
  have bounds : ((11/7:ℚ):ℝ) ≤ q ∧ q ≤ ((301994/190537:ℚ):ℝ) := by
    push_cast
    exact band
  have inside : w ∈ sortedWeightBox (fun i => (HlawkaCommonEdge1.low i:ℝ))
      (fun i => (HlawkaCommonEdge1.high i:ℝ)) ((1:ℚ):ℝ) := by
    refine ⟨by simpa using total,?_,order⟩
    intro i
    fin_cases i
    · change ((49/100:ℚ):ℝ) ≤ w 0 ∧ w 0 ≤ ((99/200:ℚ):ℝ)
      push_cast
      exact ⟨h0l,h0r⟩
    · change ((0:ℚ):ℝ) ≤ w 1 ∧ w 1 ≤ ((221/500:ℚ):ℝ)
      push_cast
      exact ⟨h1l,h1r⟩
    · change ((0:ℚ):ℝ) ≤ w 2 ∧ w 2 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h2l,h2r⟩
    · change ((1/600:ℚ):ℝ) ≤ w 3 ∧ w 3 ≤ ((1/4:ℚ):ℝ)
      push_cast
      exact ⟨h3l,h3r⟩
  exact HlawkaCommonEdge1.budget bounds w inside

theorem solution {q : ℝ}
    (band : (11/7:ℝ) ≤ q ∧ q ≤ 301994/190537)
    (w : Fin 4 → ℝ) (order : Antitone w) (total : (∑ i,w i)=1)
    (low : 49/100 ≤ w 0) (cap : w 0 ≤ 99/200)
    (second : w 1 ≤ 221/500) (tail : 1/600 ≤ w 3) :
    ScalarBudget q w 1 := by
  have h10 : w 1 ≤ w 0 := order (by decide)
  have h21 : w 2 ≤ w 1 := order (by decide)
  have h32 : w 3 ≤ w 2 := order (by decide)
  have sum : w 0+w 1+w 2+w 3=1 := by simpa only [Fin.sum_univ_four] using total
  have quarter : w 3 ≤ 1/4 := by linarith only [sum,h10,h21,h32]
  have pos : 0 ≤ w 2 := by linarith only [tail,h32]
  exact boxEdge1 band w order total low cap (pos.trans h21) second
    pos (by linarith only [second,h21]) tail quarter

#print axioms solution
