-- Prove2me | solution 1 for Hlawka330.advB3Span2Cap64p9
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:05:08.919361+00:00
-- url     : https://prove2.me/submissions/2d06de7e-09d9-48aa-a0a4-6a91458f597a

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B3Span2N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10219431470762, 10219431470765), (10440217495370, 10440217495373), (10662345721351, 10662345721354),
  (10885804092135, 10885804092138), (11110580835706, 11110580835709), (11336664453846, 11336664453849), (11564043711935, 11564043711938),
  (11792707629269, 11792707629272), (12022645469865, 12022645469868), (12253846733720, 12253846733723), (12486301148492, 12486301148495),
  (12719998661592, 12719998661595), (12954929432642, 12954929432645), (13191083826289, 13191083826292), (13428452405353, 13428452405356),
  (13667025924289, 13667025924292), (13906795322944, 13906795322947), (14147751720584, 14147751720587), (14389886410197, 14389886410200),
  (14633190853036, 14633190853039), (14877656673397, 14877656673400), (15123275653618, 15123275653621), (15370039729293, 15370039729296),
  (15617940984678, 15617940984681), (15866971648290, 15866971648293), (16117124088681, 16117124088684), (16368390810385, 16368390810388),
  (16620764450022, 16620764450025), (16874237772560, 16874237772563), (17128803667715, 17128803667718), (17384455146494, 17384455146497),
  (17641185337869, 17641185337872), (17898987485575, 17898987485578), (18157854945027, 18157854945030), (18417781180351, 18417781180354),
  (18678759761523, 18678759761526), (18940784361609, 18940784361612), (19203848754111, 19203848754114), (19467946810396, 19467946810399),
  (19733072497223, 19733072497226), (19999219874355, 19999219874358), (20266383092248, 20266383092251), (20534556389827, 20534556389830),
  (20803734092326, 20803734092329), (21073910609211, 21073910609214), (21345080432165, 21345080432168), (21617238133141, 21617238133144),
  (21890378362481, 21890378362484), (22164495847087, 22164495847090), (22439585388662, 22439585388665), (22715641861999, 22715641862002),
  (22992660213324, 22992660213327), (23270635458695, 23270635458698), (23549562682443, 23549562682446), (23829437035671, 23829437035674),
  (24110253734788, 24110253734791), (24392008060092, 24392008060095), (24674695354398, 24674695354401), (24958311021700, 24958311021703),
  (25242850525876, 25242850525879), (25528309389434, 25528309389437), (25814683192285, 25814683192288), (26101967570560, 26101967570563),
  (26390158215456, 26390158215459)
]

def supportGridAdverse375BLower330B3Span2N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower330B3Span2N64[i.val]!⟩

theorem supportGridValidAdverse375BLower330B3Span2N64 : supportGridAdverse375BLower330B3Span2N64.Valid (7/5:ℚ) (7/5:ℚ) := by
  decide +kernel


end HlawkaSchatten.MiddlePrimal

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000
set_option Elab.async false

namespace HlawkaSchatten.DiagonalCutoff4

private theorem middlePrimalMainLeNorm {p : ℝ} (hp : 1 ≤ p) (X : Matrix3)
    (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool) (i : Fin 3) :
    signedPair X signs i (orders i 0) ≤ lpNorm p (pair X i) := by
  calc
    _ ≤ |signedPair X signs i (orders i 0)| := le_abs_self _
    _ = |pair X i (orders i 0)| := abs_signedPair X signs i (orders i 0)
    _ ≤ lpNorm p (pair X i) := by
      simpa [Real.norm_eq_abs] using norm_apply_le_lpNorm hp (pair X i) (orders i 0)

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (69/20 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (222517462171/1000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (381153453621/2500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (1222517462171/1000000000000 : ℝ) ^ (69/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1222517462171/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(69/20:ℚ)) ⟨1222517462171, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6874894218097/5000000000000 : ℝ) ^ (69/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6874894218097/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(69/20:ℚ)) ⟨6874894218097, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (69/20 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(125451/100000:ℚ),(529257/250000:ℚ),(727283/1000000:ℚ),(222517462171/1000000000000:ℚ),(381153453621/2500000000000:ℚ)⟩
private def cap_Hlawka330_advB3Span2Cap64p9_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5140773/100000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p9_0_0_valid : cap_Hlawka330_advB3Span2Cap64p9_0_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p9_0_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p9_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p9_0_1_valid : cap_Hlawka330_advB3Span2Cap64p9_0_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p9_0_1) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p9_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(246017/625000:ℚ),(4843193/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p9_0_2_valid : cap_Hlawka330_advB3Span2Cap64p9_0_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p9_0_2) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p9_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p9_0_3_valid : cap_Hlawka330_advB3Span2Cap64p9_0_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p9_0_3) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p9_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(4843193/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p9_0_4_valid : cap_Hlawka330_advB3Span2Cap64p9_0_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p9_0_4) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p9_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3364064110739/5000000000000:ℚ),(37710701/100000000:ℚ),(37710701/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p9_0_5_valid : cap_Hlawka330_advB3Span2Cap64p9_0_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p9_0_5) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p9_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(21276947/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p9_0_6_valid : cap_Hlawka330_advB3Span2Cap64p9_0_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p9_0_6) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p9_0 : ChartReplay 64 34 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 8960525832983905376458604227650324336173185184501815075279999172850412545499508399357188370559195642570080405970994290545643018262257088395307166655886028881891356376183931841637127801758469594624008168031637021363312270697751542109875418857822992267256511233513453128617704847745850978054642759552499855636981553527587390388131192714398676675242295188035603077543467354793370081155142609820477764372538204787671099660277545024862277822705856941725420399686223911648430110222941019160682420728407562811613248075730720628530869297987350860295298538445778629937940636924746592787446726543624171633204772059580832207273518019419913394799736475590008565015777849680787734257836511997909214640875199611985636251660275706658959947744001747958213642514051426020535247449333167751416947673466214144404449268107718588007573434012755995416647115379456055616139284736888543639203752634537470 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p9_0_0,cap_Hlawka330_advB3Span2Cap64p9_0_1,cap_Hlawka330_advB3Span2Cap64p9_0_2,cap_Hlawka330_advB3Span2Cap64p9_0_3,cap_Hlawka330_advB3Span2Cap64p9_0_4,cap_Hlawka330_advB3Span2Cap64p9_0_5,cap_Hlawka330_advB3Span2Cap64p9_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p9_0_0 : ReplayLeaf 34 7 := (decodeReplayLeaf 12 13440213447957441947877154375937916889260006533820209966724467752816242818722226189897441128102657966040605624646290074375535839041011475793105906648515903663408888286711327996244885760 (-109839172357202630559/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p9_0_1 : ReplayLeaf 34 7 := (decodeReplayLeaf 16 3448115645801811795591760604643649947836759028256605530182194499646390631960706115082114379494031141487754874025277165531485630686809666640938622001867474488607250645506647409933268674024107093337386358211820503227898135409403008561582299821121665 (-1114227033085318479/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p9_0_2 : ReplayLeaf 34 7 := (decodeReplayLeaf 16 3257755971613113960571252601920502057767858668931364177088548332604729927681939006051002976032923769771227757320981738426869936466997613023345737471966481405378993784315886308645097971806172068923959984608870252372153339790754496449083821932904704 (-552474245513295501/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p9_0_3 : ReplayLeaf 34 7 := (decodeReplayLeaf 13 34040131638728764957373451274220926879105051467380273092566435417395898094384626942688197294326856407508158646020260054620469265875420893891561337451466203466364529159706108625575407773931146727883010 (-1116397021352362457031/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p9_0_4 : ReplayLeaf 34 7 := (decodeReplayLeaf 16 2295835997558349104951532413234183849194378370264778410395577770139141011986526297027425053915328584738019246687482817968572876667896151144584152634237308954761840896130918177971932429485734631186153303800307839813021442072451716386542530377814275 (-11116364372219465679/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p9_0_5 : ReplayLeaf 34 7 := (decodeReplayLeaf 16 2828845997333630345008121777177301118315889108502832802505788269057317251263170118087260715363075486181661281905621346940115675653498576226986444421074173714119448747568922295658051579533261763055946910463828718939197872019079445861807249724539139 (-1768273082618126883/390625000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p9_0_6 : ReplayLeaf 34 7 := (decodeReplayLeaf 16 1067230687686544324030575518456577192743280147118422477325869854674201442115548322050295224074620249256665852071587965894197754592283700275548026688405091110598131433404921357876914226885488287310030815077107330669436235847023899560920753846059270 (-7024326244758818919/1562500000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p9_0_7 : ReplayLeaf 34 7 := (decodeReplayLeaf 16 2772746194671546102083375600343434866170346705842206615544892141343779257571161334044770090650637748088714560208153153218106038509825043558865875514958290330450589929083164192279334823913567597397903647308317293101252687418633850845545165236351238 (-2263313388150023654559/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p9_0_8 : ReplayLeaf 34 7 := (decodeReplayLeaf 14 99359667671000189315283482505944350620522864624038733930329178033528087477304648021369468418595199739606414123656788118633945457349953130417022207414463132668171393592146364119370423497490033955169378416265104687366 (-223904125464882015183/50000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p9_0 : ChartTree 34 7 :=
  .split 0 true
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p9_0_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p9_0_1))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p9_0_2)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p9_0_3)))
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p9_0_4)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p9_0_5)))
    (.split 1 true
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p9_0_6)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p9_0_7))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p9_0_8))

private theorem support_Hlawka330_advB3Span2Cap64p9_0 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p9_0.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p9_0_0_valid : leaf_Hlawka330_advB3Span2Cap64p9_0_0.Valid model_Hlawka330_advB3Span2Cap64p9_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p9_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p9_0_1_valid : leaf_Hlawka330_advB3Span2Cap64p9_0_1.Valid model_Hlawka330_advB3Span2Cap64p9_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p9_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p9_0_2_valid : leaf_Hlawka330_advB3Span2Cap64p9_0_2.Valid model_Hlawka330_advB3Span2Cap64p9_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p9_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p9_0_3_valid : leaf_Hlawka330_advB3Span2Cap64p9_0_3.Valid model_Hlawka330_advB3Span2Cap64p9_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p9_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p9_0_4_valid : leaf_Hlawka330_advB3Span2Cap64p9_0_4.Valid model_Hlawka330_advB3Span2Cap64p9_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p9_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p9_0_5_valid : leaf_Hlawka330_advB3Span2Cap64p9_0_5.Valid model_Hlawka330_advB3Span2Cap64p9_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p9_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p9_0_6_valid : leaf_Hlawka330_advB3Span2Cap64p9_0_6.Valid model_Hlawka330_advB3Span2Cap64p9_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p9_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p9_0_7_valid : leaf_Hlawka330_advB3Span2Cap64p9_0_7.Valid model_Hlawka330_advB3Span2Cap64p9_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p9_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p9_0_8_valid : leaf_Hlawka330_advB3Span2Cap64p9_0_8.Valid model_Hlawka330_advB3Span2Cap64p9_0 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_0) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p9_0_8 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p9_0 : tree_Hlawka330_advB3Span2Cap64p9_0.Valid model_Hlawka330_advB3Span2Cap64p9_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p9_0_0_valid,leaf_Hlawka330_advB3Span2Cap64p9_0_1_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p9_0_2_valid,leaf_Hlawka330_advB3Span2Cap64p9_0_3_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p9_0_4_valid,leaf_Hlawka330_advB3Span2Cap64p9_0_5_valid⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p9_0_6_valid,leaf_Hlawka330_advB3Span2Cap64p9_0_7_valid⟩,leaf_Hlawka330_advB3Span2Cap64p9_0_8_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p9_0 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p9_0.orders model_Hlawka330_advB3Span2Cap64p9_0.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p9_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p9_0.orders model_Hlawka330_advB3Span2Cap64p9_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p9_0.orders model_Hlawka330_advB3Span2Cap64p9_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p9_0.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p9_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p9_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p9_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p9_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p9_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p9_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p9_0_6_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p9_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p9_0.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p9_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p9_0.signs i (model_Hlawka330_advB3Span2Cap64p9_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p9_0 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p9_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p9_0 valid_Hlawka330_advB3Span2Cap64p9_0

private def model_Hlawka330_advB3Span2Cap64p9_1 : ChartReplay 64 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![true,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 25568561132015901966107687 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p9_1_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 12 11967113133567553201626632227474996550536617058623335744334173715353330922028889457077605540431913941943869316350788017404974990143829650712229824494428473146367445702239790600759812096 (-217840860226263615453/50000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p9_1 : ChartTree 1 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p9_1_0

private theorem support_Hlawka330_advB3Span2Cap64p9_1 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p9_1.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p9_1_0_valid : leaf_Hlawka330_advB3Span2Cap64p9_1_0.Valid model_Hlawka330_advB3Span2Cap64p9_1 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_1) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p9_1_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p9_1 : tree_Hlawka330_advB3Span2Cap64p9_1.Valid model_Hlawka330_advB3Span2Cap64p9_1 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p9_1_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p9_1 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![true,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p9_1.orders model_Hlawka330_advB3Span2Cap64p9_1.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p9_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p9_1.orders model_Hlawka330_advB3Span2Cap64p9_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p9_1.orders model_Hlawka330_advB3Span2Cap64p9_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p9_1.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p9_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p9_1.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p9_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p9_1.signs i (model_Hlawka330_advB3Span2Cap64p9_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p9_1 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p9_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p9_1 valid_Hlawka330_advB3Span2Cap64p9_1

private def model_Hlawka330_advB3Span2Cap64p9_2 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 17605482075051464825714490705352825739482481593165279279750522979110004688066470261963732955957644021381 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p9_2_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 341021090747442327184474930443212773748058907898761098215496013926621961932543708094766240482637011630135251497046473038835636709036330394766629212830248070876335018784071056079070298695013473245658259806247291480666200577003934871637690007855104 (-217913451131445269271/50000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p9_2 : ChartTree 4 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p9_2_0

private theorem support_Hlawka330_advB3Span2Cap64p9_2 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p9_2.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p9_2_0_valid : leaf_Hlawka330_advB3Span2Cap64p9_2_0.Valid model_Hlawka330_advB3Span2Cap64p9_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_2) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p9_2_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p9_2 : tree_Hlawka330_advB3Span2Cap64p9_2.Valid model_Hlawka330_advB3Span2Cap64p9_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p9_2_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p9_2 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p9_2.orders model_Hlawka330_advB3Span2Cap64p9_2.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p9_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p9_2.orders model_Hlawka330_advB3Span2Cap64p9_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p9_2.orders model_Hlawka330_advB3Span2Cap64p9_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p9_2.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p9_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p9_2.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p9_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p9_2.signs i (model_Hlawka330_advB3Span2Cap64p9_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p9_2 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p9_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p9_2 valid_Hlawka330_advB3Span2Cap64p9_2

private def model_Hlawka330_advB3Span2Cap64p9_3 : ChartReplay 64 6 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 80982512176169062570832617536107858866641095336550138335137426192944100349299666638127118591451518625709296415543606099817118972318078203431745460359496568 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p9_3_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 971895923444355588131152457367096624303037200538319881007479500285174936012400111884071219675195438068577305611010043043203735541190187323792972968734883739182001092019277357836344618822109982745388956798349375475108124175741172140067761523875840 (-279968448423068193/62500000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p9_3 : ChartTree 6 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p9_3_0

private theorem support_Hlawka330_advB3Span2Cap64p9_3 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p9_3.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p9_3_0_valid : leaf_Hlawka330_advB3Span2Cap64p9_3_0.Valid model_Hlawka330_advB3Span2Cap64p9_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_3) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p9_3_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p9_3 : tree_Hlawka330_advB3Span2Cap64p9_3.Valid model_Hlawka330_advB3Span2Cap64p9_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p9_3_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p9_3 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p9_3.orders model_Hlawka330_advB3Span2Cap64p9_3.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p9_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p9_3.orders model_Hlawka330_advB3Span2Cap64p9_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p9_3.orders model_Hlawka330_advB3Span2Cap64p9_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p9_3.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p9_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p9_3.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p9_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p9_3.signs i (model_Hlawka330_advB3Span2Cap64p9_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p9_3 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p9_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p9_3 valid_Hlawka330_advB3Span2Cap64p9_3

private def model_Hlawka330_advB3Span2Cap64p9_4 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 172882412802661684764786914575919648965841330867562714426873275912062898480184 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p9_4_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 15 168679192170910152632656865312673130019460695744136038044250138992293099910619877378025763255717539325601683275518598848115272683347272090058417557267612138823371125990584352642805335614577705075947127320294627442545511978661879808 (-556886627641803434523/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p9_4 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p9_4_0

private theorem support_Hlawka330_advB3Span2Cap64p9_4 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p9_4.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p9_4_0_valid : leaf_Hlawka330_advB3Span2Cap64p9_4_0.Valid model_Hlawka330_advB3Span2Cap64p9_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_4) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p9_4_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p9_4 : tree_Hlawka330_advB3Span2Cap64p9_4.Valid model_Hlawka330_advB3Span2Cap64p9_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p9_4_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p9_4 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p9_4.orders model_Hlawka330_advB3Span2Cap64p9_4.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p9_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p9_4.orders model_Hlawka330_advB3Span2Cap64p9_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p9_4.orders model_Hlawka330_advB3Span2Cap64p9_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p9_4.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p9_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p9_4.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p9_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p9_4.signs i (model_Hlawka330_advB3Span2Cap64p9_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p9_4 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p9_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p9_4 valid_Hlawka330_advB3Span2Cap64p9_4

private def model_Hlawka330_advB3Span2Cap64p9_5 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 2230048329782298326484854299059327172118575348658077 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p9_5_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 531807231343599385994007409399062256529871064484029522518461084584681786164965612900349960650705993467234184021296725952414873506144140244765250608425074968947540996220417916253896358860278489722393126634510576002810025085025797024925683214602240 (-67551425669084889111/15625000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p9_5 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p9_5_0

private theorem support_Hlawka330_advB3Span2Cap64p9_5 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p9_5.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p9_5_0_valid : leaf_Hlawka330_advB3Span2Cap64p9_5_0.Valid model_Hlawka330_advB3Span2Cap64p9_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_5) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p9_5_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p9_5 : tree_Hlawka330_advB3Span2Cap64p9_5.Valid model_Hlawka330_advB3Span2Cap64p9_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p9_5_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p9_5 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p9_5.orders model_Hlawka330_advB3Span2Cap64p9_5.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p9_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p9_5.orders model_Hlawka330_advB3Span2Cap64p9_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p9_5.orders model_Hlawka330_advB3Span2Cap64p9_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p9_5.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p9_5.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p9_5.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p9_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p9_5.signs i (model_Hlawka330_advB3Span2Cap64p9_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p9_5 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p9_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p9_5 valid_Hlawka330_advB3Span2Cap64p9_5
private def cap_Hlawka330_advB3Span2Cap64p9_6_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(246017/625000:ℚ),(21276947/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p9_6_4_valid : cap_Hlawka330_advB3Span2Cap64p9_6_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p9_6_4) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p9_6 : ChartReplay 64 48 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 1465285129469188530745170247869148100189587956934035698471727551276645607980666174262698532482426632287918150094938585707862724112601539823763001149314727536824355463147808037685320505279202942225895720077125265915352047315856765250119251384292512570174093477774481916456436817218323997670535894391081845119367221042103265765176923523488840893613494658845517420878331119598839511704027760221158853663204767063841169067348098441444353678852370194344428434459578841210129652947086702539005409796010046443460719479036742320584233623251897856791990847859236148714773024218988990053331481531175093523508470032249871562403504928212845976729067757874503156519660869081932543021590324423254214122981427846881214653139019545361054450037509295573924256391642673259500396081570516510544840824392560134817152382033216737489873648415393138267836494741454442614631548065000316903982468235133671496720687401948376099914182932164381195123037516463879997373134285246931545768473119716869159081864756686914782324113990145337243236191391056030335343843216372655995985559568295592412191615748178248049513160215507400183942237230502626883419739942603884767175189568835830058802422538184551268860372103151762856314358020426128943156645759797723929166364235683248640 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p9_0_0,cap_Hlawka330_advB3Span2Cap64p9_0_2,cap_Hlawka330_advB3Span2Cap64p9_0_4,cap_Hlawka330_advB3Span2Cap64p9_0_3,cap_Hlawka330_advB3Span2Cap64p9_6_4,cap_Hlawka330_advB3Span2Cap64p9_0_1,cap_Hlawka330_advB3Span2Cap64p9_0_5,cap_Hlawka330_advB3Span2Cap64p9_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p9_6_0 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 329212584172371022334242957113460064742353671367230823524511910723365638295274754169837447262276894241759998063916809663346282298779740219853555380385273772295191050135128668735460238630624639176422812734330279616082786775470797878680170076799232 (-68425662551642275161/15625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p9_6_1 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 769724148204056668922647253444897885991893364216295996496457067180116972486902178810077569387091573568930725768853575350539341096322030001498669109300307813519518743809518610424227537876724295852450376031932313538733748507134600585958218747392256 (-447329194534442401647/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p9_6_2 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 901655215689987590464429606254292049163294709284672635555685586420181952122808011722791897056373730719623159486564831208652631987456905094948861723834639416439716412990955763982886198867727322248106630986028132982296227774273501186095100615573633 (-55420755883493342463/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p9_6_3 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 1695329698906456845922847198960125834196473442647794486067694034505373901040193961669722817539504985089907445537871200502757231216065068039933913905688283124540061861492302431681448724515837216128995215843041480868765201198218347009369412048224516 (-1126143212981895553791/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p9_6_4 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 1377617773345775297426444863759492621967648066031916024617670755922099473406788576925366308523565531621416750859543024333227720851634926340560867868295033436602687075861024555855738396392062833230008572522562495617316185757736015848391070635229444 (-55215966952339397379/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p9_6_5 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 1084600682955675783942058918153608440052990946139017366751062212644580446273735789098268234774466591701139631528367432162777102797845820696339874165361413056788808038911720957038493593574486775454042789304403259552701938493404055569491696582733957 (-555648336671208724419/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p9_6_6 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 3120970667760840755164271660117292236350376427161692827954406348991733583543660026524449225204638068206694846133256195229427634918732852608387250389018453093915656797581298723774143644231820975898618279991627826546203047730203715128948921323913346 (-276075230794866133557/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p9_6_7 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 2108108990911794753448063087958528041043467505399996838936527124660725987674821461556434093274492763924176840961014883340701801492191654098748418021140518383676738809206044428725788619511637810935532089334751138074881145320675669351250595761062406 (-434201012125379001/100000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p9_6_8 : ReplayLeaf 48 8 := (decodeReplayLeaf 15 1257774924468460985517922456200910294004862944316934456999535523517905077126068412594707776576204188951048144091855981205935780265947901310097631962576331441381205410101870205339439998843617245785148926041818145651720430530635502086 (-564488651292330116217/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p9_6 : ChartTree 48 8 :=
  .split 1 true
    (.split 0 false
      (.split 0 true
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p9_6_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p9_6_1))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p9_6_2))
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p9_6_3)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p9_6_4)))
    (.split 1 false
      (.leaf leaf_Hlawka330_advB3Span2Cap64p9_6_5)
      (.split 2 true
        (.split 2 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p9_6_6)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p9_6_7))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p9_6_8)))

private theorem support_Hlawka330_advB3Span2Cap64p9_6 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p9_6.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p9_6_0_valid : leaf_Hlawka330_advB3Span2Cap64p9_6_0.Valid model_Hlawka330_advB3Span2Cap64p9_6 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p9_6_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p9_6_1_valid : leaf_Hlawka330_advB3Span2Cap64p9_6_1.Valid model_Hlawka330_advB3Span2Cap64p9_6 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p9_6_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p9_6_2_valid : leaf_Hlawka330_advB3Span2Cap64p9_6_2.Valid model_Hlawka330_advB3Span2Cap64p9_6 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_6) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p9_6_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p9_6_3_valid : leaf_Hlawka330_advB3Span2Cap64p9_6_3.Valid model_Hlawka330_advB3Span2Cap64p9_6 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_6) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p9_6_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p9_6_4_valid : leaf_Hlawka330_advB3Span2Cap64p9_6_4.Valid model_Hlawka330_advB3Span2Cap64p9_6 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_6) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p9_6_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p9_6_5_valid : leaf_Hlawka330_advB3Span2Cap64p9_6_5.Valid model_Hlawka330_advB3Span2Cap64p9_6 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_6) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p9_6_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p9_6_6_valid : leaf_Hlawka330_advB3Span2Cap64p9_6_6.Valid model_Hlawka330_advB3Span2Cap64p9_6 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p9_6_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p9_6_7_valid : leaf_Hlawka330_advB3Span2Cap64p9_6_7.Valid model_Hlawka330_advB3Span2Cap64p9_6 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p9_6_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p9_6_8_valid : leaf_Hlawka330_advB3Span2Cap64p9_6_8.Valid model_Hlawka330_advB3Span2Cap64p9_6 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_6) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p9_6_8 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p9_6 : tree_Hlawka330_advB3Span2Cap64p9_6.Valid model_Hlawka330_advB3Span2Cap64p9_6 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p9_6_0_valid,leaf_Hlawka330_advB3Span2Cap64p9_6_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p9_6_2_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p9_6_3_valid,leaf_Hlawka330_advB3Span2Cap64p9_6_4_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p9_6_5_valid,⟨⟨leaf_Hlawka330_advB3Span2Cap64p9_6_6_valid,leaf_Hlawka330_advB3Span2Cap64p9_6_7_valid⟩,leaf_Hlawka330_advB3Span2Cap64p9_6_8_valid⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p9_6 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p9_6.orders model_Hlawka330_advB3Span2Cap64p9_6.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p9_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p9_6.orders model_Hlawka330_advB3Span2Cap64p9_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p9_6.orders model_Hlawka330_advB3Span2Cap64p9_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p9_6.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p9_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p9_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p9_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p9_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p9_6_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p9_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p9_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p9_0_6_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p9_6.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p9_6.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p9_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p9_6.signs i (model_Hlawka330_advB3Span2Cap64p9_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p9_6 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p9_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p9_6 valid_Hlawka330_advB3Span2Cap64p9_6
private def model_Hlawka330_advB3Span2Cap64p9_7 : ChartReplay 64 25 4 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 61033313388328999406056283882091109244643846805882530319858540624880981951578420916049492530323654568975360317652793497490937156928591109618564199044365652547276465860923465724505669129347457666855737524340604948762135488120730913907251125654675905280276903234552783590218946635174404346023685433858379373608225758635345296994613439323236971715643141555163151461077852576693817851641038406360164371401381634196355083786135570261899853085747879348149817886058979205419737283604221960726105551766029456692797137205498909103789378549086008391480497597594184268455220319510153384363325554008534376282260842976834166959039501005747372516684587462982137 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p9_0_0,cap_Hlawka330_advB3Span2Cap64p9_0_1,cap_Hlawka330_advB3Span2Cap64p9_0_2,cap_Hlawka330_advB3Span2Cap64p9_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p9_7_0 : ReplayLeaf 25 4 := (decodeReplayLeaf 16 2582645583262338609958800256825509410810060947554253039477841630603380341731951912056402933006153964783755545688606455671973566061372081600959615359156724982201056558734797168892138313709104740842743481074619571272012342027787733447932846812397824 (-10950113567775519/2500000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p9_7_1 : ReplayLeaf 25 4 := (decodeReplayLeaf 16 463088497883535844888979719922793438772838897902698659874172095821763202881839666951097766576242340781869571631333610747360371263888661670493040279466428841818553261723134684728523499101216554451811458545094531919049661241812170767235028189360258 (-2207701005133552311903/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p9_7_2 : ReplayLeaf 25 4 := (decodeReplayLeaf 16 434735345153920497706678034338263054938022094996461631008900088637108262694624597764042752877013280324134569400704103200904280705638341158611659265931405818346289534166803559430299291415161988955196142039022780567978940432084121960906880491356290 (-554866318247792240823/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p9_7_3 : ReplayLeaf 25 4 := (decodeReplayLeaf 16 344329129173298592881561486332612776569973518440867100511201514146265110084311966189452266312656071046132552360182207099654737109420282246355398750467639889263024251683056287407558661443303442372135490757360524787437884056657094721030652415930498 (-271775894470053922647/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p9_7_4 : ReplayLeaf 25 4 := (decodeReplayLeaf 16 3743585211062779278658120332719210041131411032295749642021578442018145283286930296009995694303766215773381165524404860059327714560093780630991818516563376641108548028051567346874373550733705181185400542052651825581957495602849131973538249444880514 (-27915620577857601/6250000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p9_7_5 : ReplayLeaf 25 4 := (decodeReplayLeaf 16 3418885362658027643443010133642661313545438572935631811552594715834434077241078592795987208730447682862918971443886474050308009241467679990479196997608418998823485521512099774910946518157171017142879833301050515766936210554270726326806930476851330 (-224346032542822247859/50000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p9_7 : ChartTree 25 4 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p9_7_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p9_7_1))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p9_7_2)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p9_7_3)))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p9_7_4))
    (.leaf leaf_Hlawka330_advB3Span2Cap64p9_7_5)

private theorem support_Hlawka330_advB3Span2Cap64p9_7 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p9_7.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p9_7_0_valid : leaf_Hlawka330_advB3Span2Cap64p9_7_0.Valid model_Hlawka330_advB3Span2Cap64p9_7 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p9_7_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p9_7_1_valid : leaf_Hlawka330_advB3Span2Cap64p9_7_1.Valid model_Hlawka330_advB3Span2Cap64p9_7 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p9_7_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p9_7_2_valid : leaf_Hlawka330_advB3Span2Cap64p9_7_2.Valid model_Hlawka330_advB3Span2Cap64p9_7 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p9_7_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p9_7_3_valid : leaf_Hlawka330_advB3Span2Cap64p9_7_3.Valid model_Hlawka330_advB3Span2Cap64p9_7 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p9_7_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p9_7_4_valid : leaf_Hlawka330_advB3Span2Cap64p9_7_4.Valid model_Hlawka330_advB3Span2Cap64p9_7 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_7) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p9_7_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p9_7_5_valid : leaf_Hlawka330_advB3Span2Cap64p9_7_5.Valid model_Hlawka330_advB3Span2Cap64p9_7 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_7) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p9_7_5 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p9_7 : tree_Hlawka330_advB3Span2Cap64p9_7.Valid model_Hlawka330_advB3Span2Cap64p9_7 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p9_7_0_valid,leaf_Hlawka330_advB3Span2Cap64p9_7_1_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p9_7_2_valid,leaf_Hlawka330_advB3Span2Cap64p9_7_3_valid⟩⟩,leaf_Hlawka330_advB3Span2Cap64p9_7_4_valid⟩,leaf_Hlawka330_advB3Span2Cap64p9_7_5_valid⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p9_7 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p9_7.orders model_Hlawka330_advB3Span2Cap64p9_7.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p9_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p9_7.orders model_Hlawka330_advB3Span2Cap64p9_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p9_7.orders model_Hlawka330_advB3Span2Cap64p9_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p9_7.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p9_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p9_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p9_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p9_0_6_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p9_7.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p9_7.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p9_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p9_7.signs i (model_Hlawka330_advB3Span2Cap64p9_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p9_7 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p9_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p9_7 valid_Hlawka330_advB3Span2Cap64p9_7
private def model_Hlawka330_advB3Span2Cap64p9_8 : ChartReplay 64 37 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 2788602618956416979975985212328943806948032237388182264631583843874690499618189806610705549362393635042144889741883134004154405783272899329757355255038300942368571725922637641908890344189564275531596111793481363536647072996913491926449013539170889859003735370767403990719257118459132331731300417768425051414077052482835292686044551249529464716965445581502189117043311406164810010978952579227051593318636391949888092944952584419541302215923590865866425138305693419012122511979120724643873976232725882104086809004274996948309417512185141431291702012209213071684050656653182540347646369799902575163581713388121215736418695657500222474360277939869478082232041683752606090205506021088782091699474783169441041460179733013248076177995992981165588114949634130775823154463555007364391544460780818757682017282290291071563634567434088098111650839411095363774226631902898780015780244073069352264786430562269015197014527759569479440677021059166254538911926715740642058021 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p9_0_0,cap_Hlawka330_advB3Span2Cap64p9_0_2,cap_Hlawka330_advB3Span2Cap64p9_0_4,cap_Hlawka330_advB3Span2Cap64p9_0_5,cap_Hlawka330_advB3Span2Cap64p9_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p9_8_0 : ReplayLeaf 37 5 := (decodeReplayLeaf 16 535634098595581912656472395199182118400993373817061888921867233229311320870563567477456087547253475512848796327381642389438019652196464137042613554303582546651254920797622833937151175724240741012045335233775469342034067256528951039691405227163904 (-548012736584710147941/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p9_8_1 : ReplayLeaf 37 5 := (decodeReplayLeaf 16 997406392224122202571588483500552034291927032333352229127681310416706471907738347714960485147804393597514082504573023857540867165740639339867066043326331140155255521102731429545444595060181385542729854195698064498064698825333674468448853914976386 (-1104951359657415236121/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p9_8_2 : ReplayLeaf 37 5 := (decodeReplayLeaf 16 917086980654456318294695556381837401990026802819686031481147764832641103124448065837416975682466156878001961673163470453690924642761730400618860740647430345054068927846213380732844502354469529608753903498624542506597248147832583838788706624307457 (-69727107231841845999/15625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p9_8_3 : ReplayLeaf 37 5 := (decodeReplayLeaf 16 334640035357559344971540689132962163750251514433675974269879793897088331449627513297825795739143091484652477027836147162678246704517166268782712028438811967949558611726140386927458094094991999695914143689887530209187490735306173449192072459288833 (-217115440144479289659/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p9_8_4 : ReplayLeaf 37 5 := (decodeReplayLeaf 16 2050911622655287439906843208613200433019199148892003412696004213073452471411558719224950613486528038692724225996701009192130617529181401626726901249965394553640129584350701898444243996527649418004131437998515750268140458331922733521636696143949954 (-1096380103656000416631/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p9_8_5 : ReplayLeaf 37 5 := (decodeReplayLeaf 16 2019028980489236824820578650454655121706737009067267947099884997336117282786410119577268997659192309281829030048448445876867567440551795762946952840973567289605949570472717208474937295139878521612884899508385404022993294503403791905196896049660163 (-565526761778949230601/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p9_8_6 : ReplayLeaf 37 5 := (decodeReplayLeaf 16 2800411500037319184432560857399623054412065451274348367849911363648673859915190945142035429097360286959391898818727851429456940883588087824490411042960591669456257526039591253694279897505381238356032226119900142132294542648078264936094584970571906 (-45189568836842973/10000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p9_8 : ChartTree 37 5 :=
  .split 1 true
    (.split 0 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p9_8_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p9_8_1))
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p9_8_2)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p9_8_3)))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p9_8_4)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p9_8_5)))
    (.leaf leaf_Hlawka330_advB3Span2Cap64p9_8_6)

private theorem support_Hlawka330_advB3Span2Cap64p9_8 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p9_8.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p9_8_0_valid : leaf_Hlawka330_advB3Span2Cap64p9_8_0.Valid model_Hlawka330_advB3Span2Cap64p9_8 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_8) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p9_8_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p9_8_1_valid : leaf_Hlawka330_advB3Span2Cap64p9_8_1.Valid model_Hlawka330_advB3Span2Cap64p9_8 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_8) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p9_8_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p9_8_2_valid : leaf_Hlawka330_advB3Span2Cap64p9_8_2.Valid model_Hlawka330_advB3Span2Cap64p9_8 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_8) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p9_8_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p9_8_3_valid : leaf_Hlawka330_advB3Span2Cap64p9_8_3.Valid model_Hlawka330_advB3Span2Cap64p9_8 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_8) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p9_8_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p9_8_4_valid : leaf_Hlawka330_advB3Span2Cap64p9_8_4.Valid model_Hlawka330_advB3Span2Cap64p9_8 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_8) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p9_8_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p9_8_5_valid : leaf_Hlawka330_advB3Span2Cap64p9_8_5.Valid model_Hlawka330_advB3Span2Cap64p9_8 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_8) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p9_8_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p9_8_6_valid : leaf_Hlawka330_advB3Span2Cap64p9_8_6.Valid model_Hlawka330_advB3Span2Cap64p9_8 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_8) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p9_8_6 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p9_8 : tree_Hlawka330_advB3Span2Cap64p9_8.Valid model_Hlawka330_advB3Span2Cap64p9_8 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p9_8_0_valid,leaf_Hlawka330_advB3Span2Cap64p9_8_1_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p9_8_2_valid,leaf_Hlawka330_advB3Span2Cap64p9_8_3_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p9_8_4_valid,leaf_Hlawka330_advB3Span2Cap64p9_8_5_valid⟩⟩,leaf_Hlawka330_advB3Span2Cap64p9_8_6_valid⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p9_8 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p9_8.orders model_Hlawka330_advB3Span2Cap64p9_8.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p9_8,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p9_8.orders model_Hlawka330_advB3Span2Cap64p9_8.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p9_8.orders model_Hlawka330_advB3Span2Cap64p9_8.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p9_8.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p9_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p9_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p9_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p9_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p9_0_6_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p9_8.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p9_8.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p9_8,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p9_8.signs i (model_Hlawka330_advB3Span2Cap64p9_8.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p9_8 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p9_8,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p9_8 valid_Hlawka330_advB3Span2Cap64p9_8
private def model_Hlawka330_advB3Span2Cap64p9_9 : ChartReplay 64 18 2 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 4764113666383533085698186488015159465115201328797148163149709893260542352790151118355334653795808822097914178319989109278115952113162497820176368822198621015987794678066544960737124682762236009452736146836932308342082224547434138940942719910694108513581723639213962375634578616828203580223763019869206811188120875780683784901925906858194116412434264102902179061730515418826743322384653944744488510091957420264817696494086084204850743490116346592802524937259008197076 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p9_0_3,cap_Hlawka330_advB3Span2Cap64p9_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p9_9_0 : ReplayLeaf 18 2 := (decodeReplayLeaf 16 2586515349810302494992721003522500120318529381229838602150402152095617586032553464883940347943244687667685764379504610799840258274330522902466665041955279050622707997958727137154009779246869299002488207580235418829379486903810425578841754420871424 (-1131681293492830041/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p9_9_1 : ReplayLeaf 18 2 := (decodeReplayLeaf 16 3703844808779275727542833990780228730697784731175183613434836054520843121154888658709407397704066045192516506076975323607691452446472827127953041768397942944112644591867305746889386853371017223424086696761039673819141414308342233514319019934957698 (-266622932280548133/62500000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p9_9_2 : ReplayLeaf 18 2 := (decodeReplayLeaf 16 3699717438079979987099364252572122829898010614543286707299130639059789523871202926996336952662030424381260474915853704411777753391623884622099590545743618729189438899784435561775856101785344156258052579796787404416847145518771959543268530303111298 (-1065303291885368757/250000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p9_9 : ChartTree 18 2 :=
  .split 0 true
    (.split 1 true
      (.leaf leaf_Hlawka330_advB3Span2Cap64p9_9_0)
      (.leaf leaf_Hlawka330_advB3Span2Cap64p9_9_1))
    (.leaf leaf_Hlawka330_advB3Span2Cap64p9_9_2)

private theorem support_Hlawka330_advB3Span2Cap64p9_9 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p9_9.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p9_9_0_valid : leaf_Hlawka330_advB3Span2Cap64p9_9_0.Valid model_Hlawka330_advB3Span2Cap64p9_9 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_9) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p9_9_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p9_9_1_valid : leaf_Hlawka330_advB3Span2Cap64p9_9_1.Valid model_Hlawka330_advB3Span2Cap64p9_9 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_9) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p9_9_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p9_9_2_valid : leaf_Hlawka330_advB3Span2Cap64p9_9_2.Valid model_Hlawka330_advB3Span2Cap64p9_9 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_9) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p9_9_2 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p9_9 : tree_Hlawka330_advB3Span2Cap64p9_9.Valid model_Hlawka330_advB3Span2Cap64p9_9 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_Hlawka330_advB3Span2Cap64p9_9_0_valid,leaf_Hlawka330_advB3Span2Cap64p9_9_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p9_9_2_valid⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p9_9 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p9_9.orders model_Hlawka330_advB3Span2Cap64p9_9.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p9_9,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p9_9.orders model_Hlawka330_advB3Span2Cap64p9_9.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p9_9.orders model_Hlawka330_advB3Span2Cap64p9_9.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p9_9.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p9_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p9_0_6_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p9_9.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p9_9.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p9_9,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p9_9.signs i (model_Hlawka330_advB3Span2Cap64p9_9.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p9_9 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p9_9,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p9_9 valid_Hlawka330_advB3Span2Cap64p9_9
private def cap_Hlawka330_advB3Span2Cap64p9_10_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(5140773/100000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p9_10_0_valid : cap_Hlawka330_advB3Span2Cap64p9_10_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p9_10_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p9_10 : ChartReplay 64 53 9 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 1804585611339176024747078074452262473386774775671132645341746964483256112353051940622812418077698313992957019824721248537801739633616304512102347662342710910005548487478740764652335252488056958931651258579240343460088662036769539780213847504873541379273262173428540362167603347013616257678676870882921459866133270395857849316545215817188178044938718432923690509633871920601973539534322920191676162525792180971110258972595218964219635741790893577021565093764330397646334191133283704192215548708492674798061754753137688733623296072177939836170746474099457749058207559120467496105151812518190034956209612811975073475836738108272523933030368451355847453765813550971392710935955497396481242334980835072451838420846885474930776182013251749157250153605629137887733468025574543808023938608321244712219250651908137040652377186232556212481348953458291996025702262704111201139493795220749617687821890161452020694572663520783500695770818916228268207640864292056130797387969407292292425879908478830341152582911826698574838652594719052327058791935497102196550607389280115500727564363310653506490665847482816223409029354605952848206061216243398826739141548923126003328432797934899340812607260314557440265404996810021761172707862261412892443890409359836619672801173896762286920611583829539519978544657338116660133107870883833333626151935096876755517014819710962608425479899557686706072915 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p9_10_0,cap_Hlawka330_advB3Span2Cap64p9_0_0,cap_Hlawka330_advB3Span2Cap64p9_0_2,cap_Hlawka330_advB3Span2Cap64p9_0_4,cap_Hlawka330_advB3Span2Cap64p9_6_4,cap_Hlawka330_advB3Span2Cap64p9_0_3,cap_Hlawka330_advB3Span2Cap64p9_0_6,cap_Hlawka330_advB3Span2Cap64p9_0_1,cap_Hlawka330_advB3Span2Cap64p9_0_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p9_10_0 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 1044219135456292508091589953563115789434593920347468907576891176373737075961458906283653172463316093736468573922227745738009886222216324897323092491388095207556308294799207918763927031568326018600622276347836159656059194022354819910142709514338560 (-140418389586693665157/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p9_10_1 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 396118920053260020774985091559766206281091009672275941077348663950292104584118083782819279424269075429923621364787229240142201396253504769657971860498637271598937581382312854236462261486721615827399328004366435319933375784349155260081265502638337 (-2246500702272361003761/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p9_10_2 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 921412125703708379295465340396124989903743195319563131582544347690231388205275908380555399933303060248105891402706124044653876309843793413858213480592984091036466118571722730590747350591274576806839880498200095027627836800121534693311989997592706 (-1074583138201578382791/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p9_10_3 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 2760337306328201858279465880487986310867008196689867666804178847383373636447813386024506515791936952833215689267680042076685289488329970659375704964764410762214158341260571709476486982538943262471445797053500964736757611360542602066345470419902724 (-2200791919229014722027/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p9_10_4 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 880398809883741320158458920509515908078872694137163460849588786101972304219775892418051578906905839385933002996681363489651816953520792238139688033886724665489258568422623103653002335640463784149690262957822796797600166971115964369593017288962176 (-8932245479993930307/2000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p9_10_5 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 1846284299006217466590507202810769810728162625859152563365219035454236430821044716127027522908674981972977035425290414291090889230068936436765240493826072993230512698783962352638500111308388238936175021659819955482782955431347229251722961354719492 (-1118630105522795334381/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p9_10_6 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 1301621996103341229409345025439539398272689813732805605025178182849894898234729767990992508492484028257884583409464929003978257018922860529968305233002412600469043195227900774076059626892684715686639431086815290630859779213446239854574847149867141 (-553671785634310030329/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p9_10_7 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 3008182219459001443359044395569344006495360349408619962833315976183630560047039213334551753195296905705802148626122229519927711194808798026886125165453700718414906609461039195296748068702212523610093458189942208529691679624870704396303379505877122 (-221369331196030146783/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p9_10_8 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 1051189085917711317340932998038584071183360375980633528971636400132150244554849840700252053824514433031458177130634884050476865926650831492033699404688675027558183057006151352484691782535917237071602833477168434224936038438198950753095956900577800 (-1079099263195138056279/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p9_10_9 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 1022331794831266558479383325448935786109508603941448267224870960581562990347451816921782437177689488662951241506688727622066061561664951930212056822471176796224467282446198686970882338408207388699467904391939089287042197966736343413693803087233287 (-140825271215632008483/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p9_10_10 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 480990032881307894931382781764605121103398560764043329754160989432758595010118585919535282459197993824317310960298896303655754180520463855810857108803720852588641949974182895940482371441594191791780176371135193734345263012796714523022856872231432 (-220274298135582682377/50000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p9_10 : ChartTree 53 9 :=
  .split 1 true
    (.split 0 false
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p9_10_0)
        (.split 0 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p9_10_1)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p9_10_2)))
      (.split 2 true
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p9_10_3)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p9_10_4))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p9_10_5)))
    (.split 1 false
      (.leaf leaf_Hlawka330_advB3Span2Cap64p9_10_6)
      (.split 2 false
        (.split 2 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p9_10_7)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p9_10_8))
        (.split 2 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p9_10_9)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p9_10_10))))

private theorem support_Hlawka330_advB3Span2Cap64p9_10 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p9_10.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p9_10_0_valid : leaf_Hlawka330_advB3Span2Cap64p9_10_0.Valid model_Hlawka330_advB3Span2Cap64p9_10 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_10) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p9_10_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p9_10_1_valid : leaf_Hlawka330_advB3Span2Cap64p9_10_1.Valid model_Hlawka330_advB3Span2Cap64p9_10 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p9_10_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p9_10_2_valid : leaf_Hlawka330_advB3Span2Cap64p9_10_2.Valid model_Hlawka330_advB3Span2Cap64p9_10 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p9_10_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p9_10_3_valid : leaf_Hlawka330_advB3Span2Cap64p9_10_3.Valid model_Hlawka330_advB3Span2Cap64p9_10 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p9_10_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p9_10_4_valid : leaf_Hlawka330_advB3Span2Cap64p9_10_4.Valid model_Hlawka330_advB3Span2Cap64p9_10 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p9_10_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p9_10_5_valid : leaf_Hlawka330_advB3Span2Cap64p9_10_5.Valid model_Hlawka330_advB3Span2Cap64p9_10 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_10) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p9_10_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p9_10_6_valid : leaf_Hlawka330_advB3Span2Cap64p9_10_6.Valid model_Hlawka330_advB3Span2Cap64p9_10 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_10) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p9_10_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p9_10_7_valid : leaf_Hlawka330_advB3Span2Cap64p9_10_7.Valid model_Hlawka330_advB3Span2Cap64p9_10 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p9_10_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p9_10_8_valid : leaf_Hlawka330_advB3Span2Cap64p9_10_8.Valid model_Hlawka330_advB3Span2Cap64p9_10 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p9_10_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p9_10_9_valid : leaf_Hlawka330_advB3Span2Cap64p9_10_9.Valid model_Hlawka330_advB3Span2Cap64p9_10 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p9_10_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p9_10_10_valid : leaf_Hlawka330_advB3Span2Cap64p9_10_10.Valid model_Hlawka330_advB3Span2Cap64p9_10 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p9_10_10 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p9_10 : tree_Hlawka330_advB3Span2Cap64p9_10.Valid model_Hlawka330_advB3Span2Cap64p9_10 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p9_10_0_valid,⟨leaf_Hlawka330_advB3Span2Cap64p9_10_1_valid,leaf_Hlawka330_advB3Span2Cap64p9_10_2_valid⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p9_10_3_valid,leaf_Hlawka330_advB3Span2Cap64p9_10_4_valid⟩,leaf_Hlawka330_advB3Span2Cap64p9_10_5_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p9_10_6_valid,⟨⟨leaf_Hlawka330_advB3Span2Cap64p9_10_7_valid,leaf_Hlawka330_advB3Span2Cap64p9_10_8_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p9_10_9_valid,leaf_Hlawka330_advB3Span2Cap64p9_10_10_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p9_10 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p9_10.orders model_Hlawka330_advB3Span2Cap64p9_10.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p9_10,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p9_10.orders model_Hlawka330_advB3Span2Cap64p9_10.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p9_10.orders model_Hlawka330_advB3Span2Cap64p9_10.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p9_10.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p9_10_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p9_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p9_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p9_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p9_6_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p9_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p9_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p9_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p9_0_5_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p9_10.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p9_10.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p9_10,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p9_10.signs i (model_Hlawka330_advB3Span2Cap64p9_10.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p9_10 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p9_10,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p9_10 valid_Hlawka330_advB3Span2Cap64p9_10
private def model_Hlawka330_advB3Span2Cap64p9_11 : ChartReplay 64 41 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 103904444095920421315279751223185761307340449848879058491530472878733598136440413696775155520205200818922523784826740282757341820011085278407640475074710155759177016037293344969932657989857922229056832087698656708064860973862195931525409956498727494780260157958570321060768862598242421845685542928321017891721329476675253686486106088947060710423053245314864868827523705779207605654075970055082948320298904977250773668953695403934165810754993371059451350804383169311398290132123427043471054567885055527348994635667843901548100229753170751906645248281189992963454119748879098178569539583810819482891160167600758677106680857750735157266596187562694311132012612543457886890523571066043204699000591399929076785895788676118962040677495614433461513230908350015703608503674561884900012662005530300781619060544328919389155111270104855083059633983352593268106018574789499276392723343466938985803162764623723823580999298398715293152978367023837570460256541016244574309566707464485624138775711117762974287223407771518582279364493362121196857199241744438006092556923013329520 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p9_0_0,cap_Hlawka330_advB3Span2Cap64p9_0_2,cap_Hlawka330_advB3Span2Cap64p9_0_6,cap_Hlawka330_advB3Span2Cap64p9_0_1,cap_Hlawka330_advB3Span2Cap64p9_0_4,cap_Hlawka330_advB3Span2Cap64p9_0_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p9_11_0 : ReplayLeaf 41 6 := (decodeReplayLeaf 16 329371887204682220195228059772492091225612077451165779526892253898572458743878945206250975240017140209847679159971748647063558782765592304407698653131657032259630764219420166611094502847077378602349629598537243290987068809651102126968764750156032 (-274033705702202123463/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p9_11_1 : ReplayLeaf 41 6 := (decodeReplayLeaf 16 1280158621380362127316695010595785032579579664292971169486615619332233794842593023594677725284560149632360833648368037813285202222458237689451198047451248841556018062303085901746135068961063917503386220101895400994893391261337548456707711513010306 (-2204468655092973391089/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p9_11_2 : ReplayLeaf 41 6 := (decodeReplayLeaf 16 395702637995969775996672098271602885081271472802023397000281775315204023233890801792644891072446248002853948898326825361326239545020885981826223593070679860839906866800012222856412828904733379756736432686418126431535777983214612555597394495987968 (-2230293288127157815863/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p9_11_3 : ReplayLeaf 41 6 := (decodeReplayLeaf 16 310099945006296315566283910079837380472799850607502022518463690220420123990143439893691618865437401979341910467351880095971732074614421174931214643039388012478273835473940431315566124234950628873157159109783503733310743712318087076161755632599297 (-548148223830992541627/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p9_11_4 : ReplayLeaf 41 6 := (decodeReplayLeaf 16 3728526073498610059309550848639607811302055424516896654584787519192761531476456154599749915610227196226104419958138250871787002395193367913891807474993953639427661198365885360295680702680032632077645154967247871830370298453393234365965577002258562 (-214719698262904947/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p9_11_5 : ReplayLeaf 41 6 := (decodeReplayLeaf 16 1315128606322698411596143523014097085016624479599492244076758005385692480671434377631093096453564386569117921331162494128350457968679324419739527141360179495107124993750938051644359036134525039065240336297139914104427161250421543166553770751934594 (-2242195014661714911/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p9_11_6 : ReplayLeaf 41 6 := (decodeReplayLeaf 16 3222747853963239429052011013011261651093164535969532960353499189667185505006700520181928814791337181554021814951349235754353908153231360314751463490834102811292677651528968525395860027645571301190450951160376660699782048625422911560328643874545794 (-1082801627650846862991/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p9_11_7 : ReplayLeaf 41 6 := (decodeReplayLeaf 16 1561933178967311988084307673205910179263829487455924909442462573025851265030088421483310474552821695343925136196669141362950309756161604804282744398112850438025987409670535147875192788523798947179956069406688333012437027702548839149822242693402754 (-281602668066273914799/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p9_11_8 : ReplayLeaf 41 6 := (decodeReplayLeaf 16 3572689549144451514452307128122134533392232656191789170267542705921893652504117764739418003418300417302165078137273916097178212592463906613515897005896487072713577614801080783213165063502726451467735521243914902079253115523124922980096390398730370 (-257181661932325671/62500000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p9_11 : ChartTree 41 6 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p9_11_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p9_11_1))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p9_11_2)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p9_11_3)))
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p9_11_4)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p9_11_5)))
    (.split 0 true
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p9_11_6)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p9_11_7))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p9_11_8))

private theorem support_Hlawka330_advB3Span2Cap64p9_11 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p9_11.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p9_11_0_valid : leaf_Hlawka330_advB3Span2Cap64p9_11_0.Valid model_Hlawka330_advB3Span2Cap64p9_11 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p9_11_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p9_11_1_valid : leaf_Hlawka330_advB3Span2Cap64p9_11_1.Valid model_Hlawka330_advB3Span2Cap64p9_11 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p9_11_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p9_11_2_valid : leaf_Hlawka330_advB3Span2Cap64p9_11_2.Valid model_Hlawka330_advB3Span2Cap64p9_11 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p9_11_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p9_11_3_valid : leaf_Hlawka330_advB3Span2Cap64p9_11_3.Valid model_Hlawka330_advB3Span2Cap64p9_11 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p9_11_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p9_11_4_valid : leaf_Hlawka330_advB3Span2Cap64p9_11_4.Valid model_Hlawka330_advB3Span2Cap64p9_11 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_11) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p9_11_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p9_11_5_valid : leaf_Hlawka330_advB3Span2Cap64p9_11_5.Valid model_Hlawka330_advB3Span2Cap64p9_11 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_11) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p9_11_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p9_11_6_valid : leaf_Hlawka330_advB3Span2Cap64p9_11_6.Valid model_Hlawka330_advB3Span2Cap64p9_11 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_11) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p9_11_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p9_11_7_valid : leaf_Hlawka330_advB3Span2Cap64p9_11_7.Valid model_Hlawka330_advB3Span2Cap64p9_11 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_11) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p9_11_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p9_11_8_valid : leaf_Hlawka330_advB3Span2Cap64p9_11_8.Valid model_Hlawka330_advB3Span2Cap64p9_11 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p9_11) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p9_11_8 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p9_11 : tree_Hlawka330_advB3Span2Cap64p9_11.Valid model_Hlawka330_advB3Span2Cap64p9_11 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p9_11_0_valid,leaf_Hlawka330_advB3Span2Cap64p9_11_1_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p9_11_2_valid,leaf_Hlawka330_advB3Span2Cap64p9_11_3_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p9_11_4_valid,leaf_Hlawka330_advB3Span2Cap64p9_11_5_valid⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p9_11_6_valid,leaf_Hlawka330_advB3Span2Cap64p9_11_7_valid⟩,leaf_Hlawka330_advB3Span2Cap64p9_11_8_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p9_11 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p9_11.orders model_Hlawka330_advB3Span2Cap64p9_11.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p9_11,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p9_11.orders model_Hlawka330_advB3Span2Cap64p9_11.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p9_11.orders model_Hlawka330_advB3Span2Cap64p9_11.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p9_11.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p9_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p9_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p9_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p9_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p9_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p9_0_5_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p9_11.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p9_11.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p9_11,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p9_11.signs i (model_Hlawka330_advB3Span2Cap64p9_11.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p9_11 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p9_11,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p9_11 valid_Hlawka330_advB3Span2Cap64p9_11
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (69/20 : ℝ)≤p) (hb : p≤(7/2 : ℝ))
    (i : Fin 12) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 12 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]]]
    let S : Fin 12 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![false,false,false]],![![true,true,true],![true,true,false],![true,true,false]],![![true,true,true],![true,true,false],![true,true,false]],![![true,true,true],![true,true,false],![true,false,false]],![![true,true,true],![true,true,false],![false,true,false]],![![true,true,true],![true,true,false],![false,false,false]],![![true,true,true],![true,true,false],![true,true,false]],![![true,true,true],![true,true,false],![false,true,false]],![![true,true,true],![true,true,false],![true,false,false]],![![true,true,true],![true,true,false],![false,false,false]],![![true,true,true],![true,true,false],![true,true,false]],![![true,true,true],![true,true,false],![false,true,false]]]
    OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p9_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p9_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p9_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p9_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p9_4 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p9_5 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p9_6 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p9_7 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p9_8 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p9_9 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p9_10 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p9_11 p ha hb X h

#print axioms solution
