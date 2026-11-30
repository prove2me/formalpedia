-- Prove2me | solution 1 for Hlawka330.advB3Span2Cap64p21
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:19:44.395122+00:00
-- url     : https://prove2.me/submissions/d22751c2-7472-43e6-8801-eaa67ca9b90f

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
private def cap_Hlawka330_advB3Span2Cap64p21_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(5140773/100000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p21_0_0_valid : cap_Hlawka330_advB3Span2Cap64p21_0_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p21_0_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p21_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(246017/625000:ℚ),(4843193/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p21_0_1_valid : cap_Hlawka330_advB3Span2Cap64p21_0_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p21_0_1) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p21_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3364064110739/5000000000000:ℚ),(37710701/100000000:ℚ),(37710701/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p21_0_2_valid : cap_Hlawka330_advB3Span2Cap64p21_0_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p21_0_2) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p21_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5140773/100000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p21_0_3_valid : cap_Hlawka330_advB3Span2Cap64p21_0_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p21_0_3) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p21_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(4843193/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p21_0_4_valid : cap_Hlawka330_advB3Span2Cap64p21_0_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p21_0_4) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p21_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(246017/625000:ℚ),(21276947/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p21_0_5_valid : cap_Hlawka330_advB3Span2Cap64p21_0_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p21_0_5) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p21_0 : ChartReplay 64 22 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 182249956122559571942056637024719265187461476626962687998321759090935510679682307486382778560084017165179978945935891556111926671008546134912095904649487227121506381235099884934636632655433058688048901074854031950427529106294924526211367841098580419224152336489070457702726105757573733302075022524363682971010962585393353029586559660664772142569670895730940079693980966072046667051635775556331709914925144892478062346384411824786581529977719659807870099508496435476957975991685673761204913902277238730259959698559997192680285949842780634697983359407496895439493547348212 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p21_0_0,cap_Hlawka330_advB3Span2Cap64p21_0_1,cap_Hlawka330_advB3Span2Cap64p21_0_2,cap_Hlawka330_advB3Span2Cap64p21_0_3,cap_Hlawka330_advB3Span2Cap64p21_0_4,cap_Hlawka330_advB3Span2Cap64p21_0_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p21_0_0 : ReplayLeaf 22 6 := (decodeReplayLeaf 16 2480912833124870893708409243352462371206885270460815208819822941464385513849247514713038733274049780538436717298660887685663008020679351885283403287428903721037452066615837458073675643965295746396498465570578273276207052928508638680661066263969925 (-561461524188158206953/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p21_0_1 : ReplayLeaf 22 6 := (decodeReplayLeaf 16 2523612062625239321840452767420689501233161933060393240047307198363940385630757172578301332006984388892351581338185598052611223847016891471023756718792400037484108667479428957997278820076805647602580500549613974705115182525198338945922388916871681 (-44078813361649745127/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p21_0_2 : ReplayLeaf 22 6 := (decodeReplayLeaf 16 2291064277870613036204846221088680839175186003362150115885423780866038190041740802515474668221096747820169138159157061075705803131616160300041393286587297575304412079985483356172730627065481441297258029990571987945955787811957391426791083565765122 (-2258927122008400093557/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p21_0_3 : ReplayLeaf 22 6 := (decodeReplayLeaf 16 1040910992842712857901892119780249162998347601332044087239812604025257164225118841805039154373159183145403259110005782806283660008006424637573687400024506976062556463014231321405075400451598716752688543326663682853350148228375207045586530024346114 (-275842109205532812177/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p21_0_4 : ReplayLeaf 22 6 := (decodeReplayLeaf 16 3297523592939908273910772123179235254220501122199887101593652203921467779797002680919861479710138948695426223732925145316361805703078298082738965372637043362414780140336251261103100486714726397671988742769358553157753744484488597880088601747112065 (-534976042194245271/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p21_0_5 : ReplayLeaf 22 6 := (decodeReplayLeaf 16 3332058125283458661954578931163457160929228615334673364419976914624836815865555226431325955694628910674432236538084879041306682647689503140455850540562364784345170986539505188230129440377223902325001715981920190393709045264945533738619817038278789 (-2126901735394197497589/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p21_0_6 : ReplayLeaf 22 6 := (decodeReplayLeaf 16 2228926640233420013454802307774476566685697727277235221663921655425351520671831178458206598257689628926986929890003627226243719610419983359043324562083096459040174756180046952284231731781634827153137291325399307692509526022248944859291236025356424 (-1116677835235165113783/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p21_0_7 : ReplayLeaf 22 6 := (decodeReplayLeaf 16 1040910992842712857901892119780249162997063388465455129434326423932406471826194639474419342276703286430527596812137922964698383127186525061291442061853322370048676767944691175516064924468552699846652363564333992306087725834902595258266424533107202 (-1103368432063673161089/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p21_0 : ChartTree 22 6 :=
  .split 2 false
    (.split 1 false
      (.leaf leaf_Hlawka330_advB3Span2Cap64p21_0_0)
      (.split 1 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p21_0_1)
        (.split 2 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p21_0_2)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p21_0_3))))
    (.split 1 false
      (.leaf leaf_Hlawka330_advB3Span2Cap64p21_0_4)
      (.split 1 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p21_0_5)
        (.split 2 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p21_0_6)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p21_0_7))))

private theorem support_Hlawka330_advB3Span2Cap64p21_0 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p21_0.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p21_0_0_valid : leaf_Hlawka330_advB3Span2Cap64p21_0_0.Valid model_Hlawka330_advB3Span2Cap64p21_0 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p21_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p21_0_1_valid : leaf_Hlawka330_advB3Span2Cap64p21_0_1.Valid model_Hlawka330_advB3Span2Cap64p21_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p21_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p21_0_2_valid : leaf_Hlawka330_advB3Span2Cap64p21_0_2.Valid model_Hlawka330_advB3Span2Cap64p21_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p21_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p21_0_3_valid : leaf_Hlawka330_advB3Span2Cap64p21_0_3.Valid model_Hlawka330_advB3Span2Cap64p21_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p21_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p21_0_4_valid : leaf_Hlawka330_advB3Span2Cap64p21_0_4.Valid model_Hlawka330_advB3Span2Cap64p21_0 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p21_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p21_0_5_valid : leaf_Hlawka330_advB3Span2Cap64p21_0_5.Valid model_Hlawka330_advB3Span2Cap64p21_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p21_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p21_0_6_valid : leaf_Hlawka330_advB3Span2Cap64p21_0_6.Valid model_Hlawka330_advB3Span2Cap64p21_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p21_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p21_0_7_valid : leaf_Hlawka330_advB3Span2Cap64p21_0_7.Valid model_Hlawka330_advB3Span2Cap64p21_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p21_0_7 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p21_0 : tree_Hlawka330_advB3Span2Cap64p21_0.Valid model_Hlawka330_advB3Span2Cap64p21_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_Hlawka330_advB3Span2Cap64p21_0_0_valid,⟨leaf_Hlawka330_advB3Span2Cap64p21_0_1_valid,⟨leaf_Hlawka330_advB3Span2Cap64p21_0_2_valid,leaf_Hlawka330_advB3Span2Cap64p21_0_3_valid⟩⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p21_0_4_valid,⟨leaf_Hlawka330_advB3Span2Cap64p21_0_5_valid,⟨leaf_Hlawka330_advB3Span2Cap64p21_0_6_valid,leaf_Hlawka330_advB3Span2Cap64p21_0_7_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_0 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p21_0.orders model_Hlawka330_advB3Span2Cap64p21_0.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p21_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p21_0.orders model_Hlawka330_advB3Span2Cap64p21_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p21_0.orders model_Hlawka330_advB3Span2Cap64p21_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p21_0.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p21_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p21_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p21_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p21_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p21_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p21_0_5_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p21_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p21_0.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p21_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p21_0.signs i (model_Hlawka330_advB3Span2Cap64p21_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p21_0 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p21_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p21_0 valid_Hlawka330_advB3Span2Cap64p21_0

private def model_Hlawka330_advB3Span2Cap64p21_1 : ChartReplay 64 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 15944967590564703977372268 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p21_1_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 13 39455593814017855098797207977236757274784940976439323162346069929800688005957212351836457863142533631682268142671328125617998371593592771348548865560085068092363274607114933485539233854299859812552738 (-1037749690966352037/250000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p21_1 : ChartTree 1 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p21_1_0

private theorem support_Hlawka330_advB3Span2Cap64p21_1 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p21_1.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p21_1_0_valid : leaf_Hlawka330_advB3Span2Cap64p21_1_0.Valid model_Hlawka330_advB3Span2Cap64p21_1 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_1) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p21_1_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p21_1 : tree_Hlawka330_advB3Span2Cap64p21_1.Valid model_Hlawka330_advB3Span2Cap64p21_1 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p21_1_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_1 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p21_1.orders model_Hlawka330_advB3Span2Cap64p21_1.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p21_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p21_1.orders model_Hlawka330_advB3Span2Cap64p21_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p21_1.orders model_Hlawka330_advB3Span2Cap64p21_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p21_1.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p21_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p21_1.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p21_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p21_1.signs i (model_Hlawka330_advB3Span2Cap64p21_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p21_1 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p21_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p21_1 valid_Hlawka330_advB3Span2Cap64p21_1

private def model_Hlawka330_advB3Span2Cap64p21_2 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 1233682120265438553249356942913147754660128277690988 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p21_2_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 14 177692197598492429771451577492511510762667337320113591932823013064972994926002169484520442370110190947356324120228696109999660687378601908979055846919012363704895297150484758657398654123504632829930708022572426489890 (-41509987891576393179/10000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p21_2 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p21_2_0

private theorem support_Hlawka330_advB3Span2Cap64p21_2 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p21_2.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p21_2_0_valid : leaf_Hlawka330_advB3Span2Cap64p21_2_0.Valid model_Hlawka330_advB3Span2Cap64p21_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_2) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p21_2_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p21_2 : tree_Hlawka330_advB3Span2Cap64p21_2.Valid model_Hlawka330_advB3Span2Cap64p21_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p21_2_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_2 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p21_2.orders model_Hlawka330_advB3Span2Cap64p21_2.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p21_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p21_2.orders model_Hlawka330_advB3Span2Cap64p21_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p21_2.orders model_Hlawka330_advB3Span2Cap64p21_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p21_2.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p21_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p21_2.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p21_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p21_2.signs i (model_Hlawka330_advB3Span2Cap64p21_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p21_2 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p21_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p21_2 valid_Hlawka330_advB3Span2Cap64p21_2

private def model_Hlawka330_advB3Span2Cap64p21_3 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p21_3_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 15 459112107597568045772075057996476313943347647106986265382886097853931075210380253092826956063376389045417608148184358386384053482144823991047223026360954675863723892301204350239933529551198569026116998365270966235606215046202454016 (-973889616952010241/250000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p21_3 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p21_3_0

private theorem support_Hlawka330_advB3Span2Cap64p21_3 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p21_3.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p21_3_0_valid : leaf_Hlawka330_advB3Span2Cap64p21_3_0.Valid model_Hlawka330_advB3Span2Cap64p21_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_3) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p21_3_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p21_3 : tree_Hlawka330_advB3Span2Cap64p21_3.Valid model_Hlawka330_advB3Span2Cap64p21_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p21_3_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_3 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p21_3.orders model_Hlawka330_advB3Span2Cap64p21_3.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p21_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p21_3.orders model_Hlawka330_advB3Span2Cap64p21_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p21_3.orders model_Hlawka330_advB3Span2Cap64p21_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p21_3.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p21_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p21_3.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p21_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p21_3.signs i (model_Hlawka330_advB3Span2Cap64p21_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p21_3 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p21_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p21_3 valid_Hlawka330_advB3Span2Cap64p21_3

private def model_Hlawka330_advB3Span2Cap64p21_4 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p21_4_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 1934657447805027868809416033840431744226387043849903192848880269318123419466363250161624961084585718939889740826704587448486543816236764061952518057906550518592823822032719027556166140573949048841786477791597869814309039204409566653211016516575232 (-7520454205145569719/1953125000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p21_4 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p21_4_0

private theorem support_Hlawka330_advB3Span2Cap64p21_4 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p21_4.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p21_4_0_valid : leaf_Hlawka330_advB3Span2Cap64p21_4_0.Valid model_Hlawka330_advB3Span2Cap64p21_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_4) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p21_4_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p21_4 : tree_Hlawka330_advB3Span2Cap64p21_4.Valid model_Hlawka330_advB3Span2Cap64p21_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p21_4_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_4 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p21_4.orders model_Hlawka330_advB3Span2Cap64p21_4.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p21_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p21_4.orders model_Hlawka330_advB3Span2Cap64p21_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p21_4.orders model_Hlawka330_advB3Span2Cap64p21_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p21_4.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p21_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p21_4.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p21_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p21_4.signs i (model_Hlawka330_advB3Span2Cap64p21_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p21_4 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p21_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p21_4 valid_Hlawka330_advB3Span2Cap64p21_4

private def model_Hlawka330_advB3Span2Cap64p21_5 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 108722317378374531686608043686445613324816960520724596642173206255080556221768 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p21_5_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 593330968855133854226828762748084736129311496548358687830382531892884459188423959782648493333699445757037880987723708539835791650123730921661668064382163078422508174040661738078167349709843362229496167072121461300194564797577524814599931259719680 (-1060211456082275569893/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p21_5 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p21_5_0

private theorem support_Hlawka330_advB3Span2Cap64p21_5 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p21_5.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p21_5_0_valid : leaf_Hlawka330_advB3Span2Cap64p21_5_0.Valid model_Hlawka330_advB3Span2Cap64p21_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_5) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p21_5_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p21_5 : tree_Hlawka330_advB3Span2Cap64p21_5.Valid model_Hlawka330_advB3Span2Cap64p21_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p21_5_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_5 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p21_5.orders model_Hlawka330_advB3Span2Cap64p21_5.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p21_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p21_5.orders model_Hlawka330_advB3Span2Cap64p21_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p21_5.orders model_Hlawka330_advB3Span2Cap64p21_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p21_5.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p21_5.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p21_5.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p21_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p21_5.signs i (model_Hlawka330_advB3Span2Cap64p21_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p21_5 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p21_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p21_5 valid_Hlawka330_advB3Span2Cap64p21_5

private def model_Hlawka330_advB3Span2Cap64p21_6 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 2192542814954816381446586366525832584704720771250796 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p21_6_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 8 4575725466598744820263782446668955978680453194429421418185585484886384359613511980147380485510423570993862084784052350976 (-17308092835119969/3906250000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p21_6 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p21_6_0

private theorem support_Hlawka330_advB3Span2Cap64p21_6 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p21_6.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p21_6_0_valid : leaf_Hlawka330_advB3Span2Cap64p21_6_0.Valid model_Hlawka330_advB3Span2Cap64p21_6 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_6) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p21_6_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p21_6 : tree_Hlawka330_advB3Span2Cap64p21_6.Valid model_Hlawka330_advB3Span2Cap64p21_6 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p21_6_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_6 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p21_6.orders model_Hlawka330_advB3Span2Cap64p21_6.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p21_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p21_6.orders model_Hlawka330_advB3Span2Cap64p21_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p21_6.orders model_Hlawka330_advB3Span2Cap64p21_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p21_6.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p21_6.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p21_6.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p21_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p21_6.signs i (model_Hlawka330_advB3Span2Cap64p21_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p21_6 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p21_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p21_6 valid_Hlawka330_advB3Span2Cap64p21_6

private def model_Hlawka330_advB3Span2Cap64p21_7 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p21_7_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 2203168907934077870861853600013503010816928918581897735068340390370373411851820082777659212323962041661130179401334652481259444717038920474340795325869111757035828882942794067126955715833707380135933653806258061838791503935704323508060701757693952 (-98537396999820284061/25000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p21_7 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p21_7_0

private theorem support_Hlawka330_advB3Span2Cap64p21_7 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p21_7.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p21_7_0_valid : leaf_Hlawka330_advB3Span2Cap64p21_7_0.Valid model_Hlawka330_advB3Span2Cap64p21_7 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_7) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p21_7_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p21_7 : tree_Hlawka330_advB3Span2Cap64p21_7.Valid model_Hlawka330_advB3Span2Cap64p21_7 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p21_7_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_7 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p21_7.orders model_Hlawka330_advB3Span2Cap64p21_7.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p21_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p21_7.orders model_Hlawka330_advB3Span2Cap64p21_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p21_7.orders model_Hlawka330_advB3Span2Cap64p21_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p21_7.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p21_7.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p21_7.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p21_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p21_7.signs i (model_Hlawka330_advB3Span2Cap64p21_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p21_7 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p21_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p21_7 valid_Hlawka330_advB3Span2Cap64p21_7

private def model_Hlawka330_advB3Span2Cap64p21_8 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p21_8_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 2243345544224306725851202185696992062687157262352269963064883480362597920225711647096379495133612046651957888794813240415333624135695563516753556710619707179003362422153789025628192257050297011997741095096943324661238069581521036835959838725472256 (-1086950954837337300579/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p21_8 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p21_8_0

private theorem support_Hlawka330_advB3Span2Cap64p21_8 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p21_8.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p21_8_0_valid : leaf_Hlawka330_advB3Span2Cap64p21_8_0.Valid model_Hlawka330_advB3Span2Cap64p21_8 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_8) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p21_8_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p21_8 : tree_Hlawka330_advB3Span2Cap64p21_8.Valid model_Hlawka330_advB3Span2Cap64p21_8 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p21_8_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_8 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p21_8.orders model_Hlawka330_advB3Span2Cap64p21_8.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p21_8,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p21_8.orders model_Hlawka330_advB3Span2Cap64p21_8.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p21_8.orders model_Hlawka330_advB3Span2Cap64p21_8.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p21_8.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p21_8.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p21_8.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p21_8,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p21_8.signs i (model_Hlawka330_advB3Span2Cap64p21_8.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p21_8 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p21_8,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p21_8 valid_Hlawka330_advB3Span2Cap64p21_8

private def model_Hlawka330_advB3Span2Cap64p21_9 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p21_9_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 13 29334082784768682719356073327375141556315284932173328759094071943993178863116721175588732063401243157749860487034336187328770274544918456476031077685942712984435512721381024241180448056344416552439808 (-256435286052928287/62500000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p21_9 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p21_9_0

private theorem support_Hlawka330_advB3Span2Cap64p21_9 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p21_9.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p21_9_0_valid : leaf_Hlawka330_advB3Span2Cap64p21_9_0.Valid model_Hlawka330_advB3Span2Cap64p21_9 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_9) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p21_9_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p21_9 : tree_Hlawka330_advB3Span2Cap64p21_9.Valid model_Hlawka330_advB3Span2Cap64p21_9 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p21_9_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_9 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p21_9.orders model_Hlawka330_advB3Span2Cap64p21_9.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p21_9,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p21_9.orders model_Hlawka330_advB3Span2Cap64p21_9.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p21_9.orders model_Hlawka330_advB3Span2Cap64p21_9.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p21_9.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p21_9.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p21_9.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p21_9,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p21_9.signs i (model_Hlawka330_advB3Span2Cap64p21_9.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p21_9 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p21_9,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p21_9 valid_Hlawka330_advB3Span2Cap64p21_9

private def model_Hlawka330_advB3Span2Cap64p21_10 : ChartReplay 64 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 15944967590564703977372268 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p21_10_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 11 123559926229396735366813117614593601989094575880076432690829395639683418710699527734891416076779996192731636583790160985614155893449260161712692971347292461232773566464 (-563160951437554149/125000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p21_10 : ChartTree 1 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p21_10_0

private theorem support_Hlawka330_advB3Span2Cap64p21_10 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p21_10.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p21_10_0_valid : leaf_Hlawka330_advB3Span2Cap64p21_10_0.Valid model_Hlawka330_advB3Span2Cap64p21_10 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_10) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p21_10_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p21_10 : tree_Hlawka330_advB3Span2Cap64p21_10.Valid model_Hlawka330_advB3Span2Cap64p21_10 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p21_10_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_10 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p21_10.orders model_Hlawka330_advB3Span2Cap64p21_10.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p21_10,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p21_10.orders model_Hlawka330_advB3Span2Cap64p21_10.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p21_10.orders model_Hlawka330_advB3Span2Cap64p21_10.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p21_10.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p21_10.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p21_10.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p21_10,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p21_10.signs i (model_Hlawka330_advB3Span2Cap64p21_10.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p21_10 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p21_10,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p21_10 valid_Hlawka330_advB3Span2Cap64p21_10

private def model_Hlawka330_advB3Span2Cap64p21_11 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 2240295851676954478019221576524066970048707376977584 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p21_11_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 769259311747293061258130936718853914009138315244351582089685621106562264202837750546092233594698103278458691182891641813825950028081181851061900134517598453878551547366229033336161008428139566608229568517512863024838120700152266786 (-498777957778279198311/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p21_11 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p21_11_0

private theorem support_Hlawka330_advB3Span2Cap64p21_11 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p21_11.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p21_11_0_valid : leaf_Hlawka330_advB3Span2Cap64p21_11_0.Valid model_Hlawka330_advB3Span2Cap64p21_11 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_11) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p21_11_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p21_11 : tree_Hlawka330_advB3Span2Cap64p21_11.Valid model_Hlawka330_advB3Span2Cap64p21_11 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p21_11_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_11 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p21_11.orders model_Hlawka330_advB3Span2Cap64p21_11.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p21_11,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p21_11.orders model_Hlawka330_advB3Span2Cap64p21_11.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p21_11.orders model_Hlawka330_advB3Span2Cap64p21_11.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p21_11.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p21_11.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p21_11.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p21_11,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p21_11.signs i (model_Hlawka330_advB3Span2Cap64p21_11.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p21_11 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p21_11,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p21_11 valid_Hlawka330_advB3Span2Cap64p21_11

private def model_Hlawka330_advB3Span2Cap64p21_12 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 2240295851676954478019221576524066970048707376977584 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p21_12_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 3572041423350962705328141246131955172463249327014432872547045546122028612054365553526310179792485911272908053928920730030383690880973544592109548277784717749410654409762157501312010047617646096725711659199784360768317181034125149913247391531503650 (-51427001618526351753/12500000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p21_12 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p21_12_0

private theorem support_Hlawka330_advB3Span2Cap64p21_12 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p21_12.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p21_12_0_valid : leaf_Hlawka330_advB3Span2Cap64p21_12_0.Valid model_Hlawka330_advB3Span2Cap64p21_12 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_12) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p21_12_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p21_12 : tree_Hlawka330_advB3Span2Cap64p21_12.Valid model_Hlawka330_advB3Span2Cap64p21_12 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p21_12_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_12 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p21_12.orders model_Hlawka330_advB3Span2Cap64p21_12.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p21_12,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p21_12.orders model_Hlawka330_advB3Span2Cap64p21_12.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p21_12.orders model_Hlawka330_advB3Span2Cap64p21_12.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p21_12.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p21_12.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p21_12.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p21_12,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p21_12.signs i (model_Hlawka330_advB3Span2Cap64p21_12.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p21_12 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p21_12,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p21_12 valid_Hlawka330_advB3Span2Cap64p21_12

private def model_Hlawka330_advB3Span2Cap64p21_13 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 3571492071678669738985286839993206633729192142594928 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p21_13_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 14 147335185351362552243485126552241848010815512047369209849613440910449581878431152133322276977196433340088331560429003066464052786075032962636695741075538951264465562168604995265622997253286271609865302222744438734848 (-269483447346433401/62500000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p21_13 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p21_13_0

private theorem support_Hlawka330_advB3Span2Cap64p21_13 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p21_13.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p21_13_0_valid : leaf_Hlawka330_advB3Span2Cap64p21_13_0.Valid model_Hlawka330_advB3Span2Cap64p21_13 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_13) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p21_13_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p21_13 : tree_Hlawka330_advB3Span2Cap64p21_13.Valid model_Hlawka330_advB3Span2Cap64p21_13 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p21_13_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_13 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p21_13.orders model_Hlawka330_advB3Span2Cap64p21_13.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p21_13,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p21_13.orders model_Hlawka330_advB3Span2Cap64p21_13.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p21_13.orders model_Hlawka330_advB3Span2Cap64p21_13.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p21_13.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p21_13.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p21_13.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p21_13,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p21_13.signs i (model_Hlawka330_advB3Span2Cap64p21_13.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p21_13 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p21_13,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p21_13 valid_Hlawka330_advB3Span2Cap64p21_13

private def model_Hlawka330_advB3Span2Cap64p21_14 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 1808598446060733233912696704209147862704259042677364 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p21_14_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 2747836316035504011310666595129561143820519444722291726983145284136538791571842874882690649254133584173921433783448899431558367890131415770123460342306988645025201954441968753210692858267039752523848689000138734110500440467484564271226932403982336 (-221852975205173431617/50000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p21_14 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p21_14_0

private theorem support_Hlawka330_advB3Span2Cap64p21_14 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p21_14.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p21_14_0_valid : leaf_Hlawka330_advB3Span2Cap64p21_14_0.Valid model_Hlawka330_advB3Span2Cap64p21_14 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_14) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p21_14_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p21_14 : tree_Hlawka330_advB3Span2Cap64p21_14.Valid model_Hlawka330_advB3Span2Cap64p21_14 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p21_14_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_14 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p21_14.orders model_Hlawka330_advB3Span2Cap64p21_14.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p21_14,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p21_14.orders model_Hlawka330_advB3Span2Cap64p21_14.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p21_14.orders model_Hlawka330_advB3Span2Cap64p21_14.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p21_14.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p21_14.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p21_14.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p21_14,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p21_14.signs i (model_Hlawka330_advB3Span2Cap64p21_14.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p21_14 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p21_14,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p21_14 valid_Hlawka330_advB3Span2Cap64p21_14

private def model_Hlawka330_advB3Span2Cap64p21_15 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 2240295851676954478019221576524066970048707376977584 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p21_15_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 766983900771101077041500543490164288643738434693840179280742812074645676715997216730384361630021662862484098519883887370939859869901343590418337137738214878160534996925699124253964839304499912674491053474581572973174672128413110306 (-994605211055633768589/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p21_15 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p21_15_0

private theorem support_Hlawka330_advB3Span2Cap64p21_15 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p21_15.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p21_15_0_valid : leaf_Hlawka330_advB3Span2Cap64p21_15_0.Valid model_Hlawka330_advB3Span2Cap64p21_15 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_15) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p21_15_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p21_15 : tree_Hlawka330_advB3Span2Cap64p21_15.Valid model_Hlawka330_advB3Span2Cap64p21_15 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p21_15_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_15 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p21_15.orders model_Hlawka330_advB3Span2Cap64p21_15.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p21_15,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p21_15.orders model_Hlawka330_advB3Span2Cap64p21_15.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p21_15.orders model_Hlawka330_advB3Span2Cap64p21_15.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p21_15.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p21_15.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p21_15.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p21_15,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p21_15.signs i (model_Hlawka330_advB3Span2Cap64p21_15.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p21_15 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p21_15,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p21_15 valid_Hlawka330_advB3Span2Cap64p21_15

private def model_Hlawka330_advB3Span2Cap64p21_16 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 68757013295427409424212578348233723165145146670080393958429300631144010789400 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p21_16_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3360065635233682514137863113876113594062551065002721820158454330891219371604914000138321216094889068572373891425007004976172357452984252891700025232002572973864504659653375070499784741533194835698186386441792417898437365092197333333530348741042210 (-204107653472208845121/50000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p21_16 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p21_16_0

private theorem support_Hlawka330_advB3Span2Cap64p21_16 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p21_16.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p21_16_0_valid : leaf_Hlawka330_advB3Span2Cap64p21_16_0.Valid model_Hlawka330_advB3Span2Cap64p21_16 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_16) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p21_16_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p21_16 : tree_Hlawka330_advB3Span2Cap64p21_16.Valid model_Hlawka330_advB3Span2Cap64p21_16 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p21_16_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_16 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p21_16.orders model_Hlawka330_advB3Span2Cap64p21_16.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p21_16,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p21_16.orders model_Hlawka330_advB3Span2Cap64p21_16.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p21_16.orders model_Hlawka330_advB3Span2Cap64p21_16.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p21_16.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p21_16.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p21_16.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p21_16,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p21_16.signs i (model_Hlawka330_advB3Span2Cap64p21_16.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p21_16 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p21_16,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p21_16 valid_Hlawka330_advB3Span2Cap64p21_16

private def model_Hlawka330_advB3Span2Cap64p21_17 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 2204182577470411365666081809585499128086207331859052 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p21_17_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 3262789957852899236500018035726044074617022937107628199765583605419501922837867853724770289515758353341365254496380359741880250840084497559849454094927387288579088913747938134958532695121065133479058137790765918647452313479072762921218167560831010 (-26792676686378434713/6250000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p21_17 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p21_17_0

private theorem support_Hlawka330_advB3Span2Cap64p21_17 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p21_17.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p21_17_0_valid : leaf_Hlawka330_advB3Span2Cap64p21_17_0.Valid model_Hlawka330_advB3Span2Cap64p21_17 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_17) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p21_17_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p21_17 : tree_Hlawka330_advB3Span2Cap64p21_17.Valid model_Hlawka330_advB3Span2Cap64p21_17 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p21_17_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_17 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p21_17.orders model_Hlawka330_advB3Span2Cap64p21_17.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p21_17,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p21_17.orders model_Hlawka330_advB3Span2Cap64p21_17.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p21_17.orders model_Hlawka330_advB3Span2Cap64p21_17.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p21_17.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p21_17.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p21_17.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p21_17,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p21_17.signs i (model_Hlawka330_advB3Span2Cap64p21_17.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p21_17 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p21_17,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p21_17 valid_Hlawka330_advB3Span2Cap64p21_17

private def model_Hlawka330_advB3Span2Cap64p21_18 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 1677665819693023097267092458539481161542034970807702 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p21_18_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 3038358475056588514297818369393391567006227754804395193141150092267565713812342622749810363535816266171812611723386784285119496320738938677008453829159094642817482764113724876280501462312207174363263504690636359143000381872572886039173539848073216 (-553402509038093576601/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p21_18 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p21_18_0

private theorem support_Hlawka330_advB3Span2Cap64p21_18 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p21_18.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p21_18_0_valid : leaf_Hlawka330_advB3Span2Cap64p21_18_0.Valid model_Hlawka330_advB3Span2Cap64p21_18 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_18) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p21_18_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p21_18 : tree_Hlawka330_advB3Span2Cap64p21_18.Valid model_Hlawka330_advB3Span2Cap64p21_18 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p21_18_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_18 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p21_18.orders model_Hlawka330_advB3Span2Cap64p21_18.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p21_18,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p21_18.orders model_Hlawka330_advB3Span2Cap64p21_18.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p21_18.orders model_Hlawka330_advB3Span2Cap64p21_18.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p21_18.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p21_18.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p21_18.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p21_18,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p21_18.signs i (model_Hlawka330_advB3Span2Cap64p21_18.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p21_18 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p21_18,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p21_18 valid_Hlawka330_advB3Span2Cap64p21_18

private def model_Hlawka330_advB3Span2Cap64p21_19 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 2192268035207235986884633082003063354230549200796268 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p21_19_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 851854903728312168082238926178333133559262926796230724090147121903850536721269753965362979920981145451414942987401482181054171480247548958950344478873862104714495206828690758094450175940976031757504677259530989796148221264921088034 (-44186550451605266577/10000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p21_19 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p21_19_0

private theorem support_Hlawka330_advB3Span2Cap64p21_19 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p21_19.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p21_19_0_valid : leaf_Hlawka330_advB3Span2Cap64p21_19_0.Valid model_Hlawka330_advB3Span2Cap64p21_19 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_19) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p21_19_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p21_19 : tree_Hlawka330_advB3Span2Cap64p21_19.Valid model_Hlawka330_advB3Span2Cap64p21_19 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p21_19_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_19 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p21_19.orders model_Hlawka330_advB3Span2Cap64p21_19.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p21_19,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p21_19.orders model_Hlawka330_advB3Span2Cap64p21_19.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p21_19.orders model_Hlawka330_advB3Span2Cap64p21_19.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p21_19.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p21_19.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p21_19.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p21_19,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p21_19.signs i (model_Hlawka330_advB3Span2Cap64p21_19.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p21_19 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p21_19,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p21_19 valid_Hlawka330_advB3Span2Cap64p21_19

private def model_Hlawka330_advB3Span2Cap64p21_20 : ChartReplay 64 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 15944967590564703977372268 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p21_20_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 15 842552130025035920048872897009958538916454387857977165721813462701266758326121056298328554293961440885154398839498442021124249614457243050678228723187736775044908565143619682366992465739028258167849430052955719729703081681412698146 (-273150045578463298737/62500000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p21_20 : ChartTree 1 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p21_20_0

private theorem support_Hlawka330_advB3Span2Cap64p21_20 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p21_20.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p21_20_0_valid : leaf_Hlawka330_advB3Span2Cap64p21_20_0.Valid model_Hlawka330_advB3Span2Cap64p21_20 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_20) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p21_20_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p21_20 : tree_Hlawka330_advB3Span2Cap64p21_20.Valid model_Hlawka330_advB3Span2Cap64p21_20 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p21_20_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_20 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p21_20.orders model_Hlawka330_advB3Span2Cap64p21_20.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p21_20,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p21_20.orders model_Hlawka330_advB3Span2Cap64p21_20.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p21_20.orders model_Hlawka330_advB3Span2Cap64p21_20.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p21_20.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p21_20.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p21_20.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p21_20,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p21_20.signs i (model_Hlawka330_advB3Span2Cap64p21_20.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p21_20 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p21_20,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p21_20 valid_Hlawka330_advB3Span2Cap64p21_20

private def model_Hlawka330_advB3Span2Cap64p21_21 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 272957339081583788864046464296927113783390709546524893566421137329515827522948 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p21_21_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3644831057763092441074554463082628344932348291954348225048698719844058849971429290055007844335475138577540051001663859108814110601053385025062391733281013165738083032134866114461610631099869892154234030042763768688435827427815322754578265794412578 (-532886429957178937251/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p21_21 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p21_21_0

private theorem support_Hlawka330_advB3Span2Cap64p21_21 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p21_21.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p21_21_0_valid : leaf_Hlawka330_advB3Span2Cap64p21_21_0.Valid model_Hlawka330_advB3Span2Cap64p21_21 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_21) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p21_21_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p21_21 : tree_Hlawka330_advB3Span2Cap64p21_21.Valid model_Hlawka330_advB3Span2Cap64p21_21 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p21_21_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_21 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p21_21.orders model_Hlawka330_advB3Span2Cap64p21_21.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p21_21,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p21_21.orders model_Hlawka330_advB3Span2Cap64p21_21.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p21_21.orders model_Hlawka330_advB3Span2Cap64p21_21.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p21_21.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p21_21.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p21_21.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p21_21,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p21_21.signs i (model_Hlawka330_advB3Span2Cap64p21_21.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p21_21 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p21_21,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p21_21 valid_Hlawka330_advB3Span2Cap64p21_21

private def model_Hlawka330_advB3Span2Cap64p21_22 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 12496212541733588086990343429607456802209193817228208760503617263689377157499722304808880982451756570848 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p21_22_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 15 606247895689271952199392122843454253742656860081028216980768763930511921707691115293910489345543957147468871749868037396620787628752054795899516724726065347323101265009621105835895002924278659873686922804411341065838900687464202240 (-1111790012905276611/250000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p21_22 : ChartTree 4 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p21_22_0

private theorem support_Hlawka330_advB3Span2Cap64p21_22 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p21_22.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p21_22_0_valid : leaf_Hlawka330_advB3Span2Cap64p21_22_0.Valid model_Hlawka330_advB3Span2Cap64p21_22 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_22) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p21_22_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p21_22 : tree_Hlawka330_advB3Span2Cap64p21_22.Valid model_Hlawka330_advB3Span2Cap64p21_22 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p21_22_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_22 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p21_22.orders model_Hlawka330_advB3Span2Cap64p21_22.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p21_22,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p21_22.orders model_Hlawka330_advB3Span2Cap64p21_22.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p21_22.orders model_Hlawka330_advB3Span2Cap64p21_22.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p21_22.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p21_22.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p21_22.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p21_22,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p21_22.signs i (model_Hlawka330_advB3Span2Cap64p21_22.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p21_22 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p21_22,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p21_22 valid_Hlawka330_advB3Span2Cap64p21_22

private def model_Hlawka330_advB3Span2Cap64p21_23 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 12907956620291975943801392528649675187703099641303579510226913484735132674762541293077064026595114646124 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p21_23_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 15 812135701357659419848990113074032159226250979543843348403766826719262306872096491089671284719158389109609201411706342800727631424113755675677377482449924845172235873724213569610793514767091195146210180340844990974271323823228641314 (-526578461187892317/125000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p21_23 : ChartTree 4 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p21_23_0

private theorem support_Hlawka330_advB3Span2Cap64p21_23 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p21_23.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p21_23_0_valid : leaf_Hlawka330_advB3Span2Cap64p21_23_0.Valid model_Hlawka330_advB3Span2Cap64p21_23 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_23) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p21_23_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p21_23 : tree_Hlawka330_advB3Span2Cap64p21_23.Valid model_Hlawka330_advB3Span2Cap64p21_23 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p21_23_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_23 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p21_23.orders model_Hlawka330_advB3Span2Cap64p21_23.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p21_23,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p21_23.orders model_Hlawka330_advB3Span2Cap64p21_23.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p21_23.orders model_Hlawka330_advB3Span2Cap64p21_23.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p21_23.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p21_23.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p21_23.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p21_23,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p21_23.signs i (model_Hlawka330_advB3Span2Cap64p21_23.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p21_23 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p21_23,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p21_23 valid_Hlawka330_advB3Span2Cap64p21_23

private def model_Hlawka330_advB3Span2Cap64p21_24 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 12526203538556574357662990597735244600316311559015083360412602901571623054202421003266456084986343750252 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p21_24_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 15 794667714849687570598338752062515300645171887048695105837362831160639677217621213600118914116976612197985069283345935152789993206675604309504489676916871374532463760102598421482529419251863700633208636811336623308779043772938674210 (-257626218460335779259/62500000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p21_24 : ChartTree 4 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p21_24_0

private theorem support_Hlawka330_advB3Span2Cap64p21_24 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p21_24.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p21_24_0_valid : leaf_Hlawka330_advB3Span2Cap64p21_24_0.Valid model_Hlawka330_advB3Span2Cap64p21_24 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_24) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p21_24_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p21_24 : tree_Hlawka330_advB3Span2Cap64p21_24.Valid model_Hlawka330_advB3Span2Cap64p21_24 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p21_24_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_24 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p21_24.orders model_Hlawka330_advB3Span2Cap64p21_24.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p21_24,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p21_24.orders model_Hlawka330_advB3Span2Cap64p21_24.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p21_24.orders model_Hlawka330_advB3Span2Cap64p21_24.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p21_24.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p21_24.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p21_24.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p21_24,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p21_24.signs i (model_Hlawka330_advB3Span2Cap64p21_24.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p21_24 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p21_24,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p21_24 valid_Hlawka330_advB3Span2Cap64p21_24

private def model_Hlawka330_advB3Span2Cap64p21_25 : ChartReplay 64 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 15944967590564703977372268 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p21_25_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 15 841506695781631872754946000998833011320845135140241174375049394715726957741284601864322264688417049275579431315541523874219603897753545312792872123249970723078060908565310241067683048282504903446928403212327618918985297748651470882 (-1091244465838819885137/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p21_25 : ChartTree 1 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p21_25_0

private theorem support_Hlawka330_advB3Span2Cap64p21_25 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p21_25.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p21_25_0_valid : leaf_Hlawka330_advB3Span2Cap64p21_25_0.Valid model_Hlawka330_advB3Span2Cap64p21_25 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_25) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p21_25_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p21_25 : tree_Hlawka330_advB3Span2Cap64p21_25.Valid model_Hlawka330_advB3Span2Cap64p21_25 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p21_25_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_25 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p21_25.orders model_Hlawka330_advB3Span2Cap64p21_25.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p21_25,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p21_25.orders model_Hlawka330_advB3Span2Cap64p21_25.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p21_25.orders model_Hlawka330_advB3Span2Cap64p21_25.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p21_25.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p21_25.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p21_25.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p21_25,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p21_25.signs i (model_Hlawka330_advB3Span2Cap64p21_25.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p21_25 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p21_25,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p21_25 valid_Hlawka330_advB3Span2Cap64p21_25

private def model_Hlawka330_advB3Span2Cap64p21_26 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 1278943729196367380821911914336637050109461930971961 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p21_26_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 700719520966432231465838352959488521367344766322785281707923789258228963966306164231585002509855517631490332817494993154629683861202708237422510214740441848755940673486248608138536095748785268366621946591752665558330936667357966336 (-549967593767953523589/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p21_26 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p21_26_0

private theorem support_Hlawka330_advB3Span2Cap64p21_26 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p21_26.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p21_26_0_valid : leaf_Hlawka330_advB3Span2Cap64p21_26_0.Valid model_Hlawka330_advB3Span2Cap64p21_26 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_26) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p21_26_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p21_26 : tree_Hlawka330_advB3Span2Cap64p21_26.Valid model_Hlawka330_advB3Span2Cap64p21_26 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p21_26_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_26 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p21_26.orders model_Hlawka330_advB3Span2Cap64p21_26.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p21_26,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p21_26.orders model_Hlawka330_advB3Span2Cap64p21_26.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p21_26.orders model_Hlawka330_advB3Span2Cap64p21_26.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p21_26.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p21_26.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p21_26.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p21_26,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p21_26.signs i (model_Hlawka330_advB3Span2Cap64p21_26.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p21_26 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p21_26,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p21_26 valid_Hlawka330_advB3Span2Cap64p21_26
private def cap_Hlawka330_advB3Span2Cap64p21_27_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p21_27_2_valid : cap_Hlawka330_advB3Span2Cap64p21_27_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p21_27_2) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p21_27_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(21276947/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p21_27_3_valid : cap_Hlawka330_advB3Span2Cap64p21_27_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p21_27_3) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p21_27 : ChartReplay 64 94 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 1242708613269351789299380841977506845686149576408194137585302442830359470937936115360911114692124540736569617719134612435230993175265452786129915681775293073205338932292498773351290928288643918228373845131741198627976677928636266226799916186825872226728734850119120312631268260367048060984903225150260483278680541068743836410448850490396531310961843553783167328228515866855313576050273603226788927538831808984740881533259732627519601750518333775592404362989551638624991774664778368700373528039135202702349311812170527270451163265662478625349789535657683271540564670008411191767249064979134202164645914487482908560046554131029780359296404799642712829883475889571109133546583213032282218754053420232829956393611561500006298729546492431619962694148997896879235175885033158583730570183825065002533297515844308708527172293896190583204343186177365311957715679814056188984955387476822450702625479051830978354237670432640414151224263887176603230513335158611526545348851166352392583998872598557800166971853383915548712213440469036148340733527804932372579941955343679607789439432733173628993886686533594358169949662529854487949754324537613640464060623426719834515842068388034287963510292613434639558201550216793721686331469908759201596079528603441941829102350455052830536854972651560570936167778672213604828076565977154731980744859203737971428617177615475676064077323920978649109890840061758735685333086872314169244172572467594705840088496453316835111319240536916458649634921795051045714744339666658256786472122638504170758241724293901937784800134461621241773677282202836257746948372094999756657877674017648679076577941381228759247356423082350899021954079744614042311652848225284839381809436526110420510450723921666517838766491886922103596573829972500720446965399140545499993317040986248658571667484567869951273494747259166751445668234552222294060840109218440404042452636566589811780638409426311021254983164367982950888068683029475263671124467701190628026335838813796562000187378999574102055914881589352248150887963848574912274090361556156758435074745466016484008300360085370856172319375608391569560775943620952384380012751990238763678781043374157896724635312556245627844376165044284777517459934258668147052623263790125574592372319734705809190338558986732320448967921702571723630638803274861659766932904711517949149121447246547073677778606759177944315810429533938730376889644343615286253838586438545619535318706337113314442986639300149137148438 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p21_0_3,cap_Hlawka330_advB3Span2Cap64p21_0_1,cap_Hlawka330_advB3Span2Cap64p21_27_2,cap_Hlawka330_advB3Span2Cap64p21_27_3,cap_Hlawka330_advB3Span2Cap64p21_0_4,cap_Hlawka330_advB3Span2Cap64p21_0_2,cap_Hlawka330_advB3Span2Cap64p21_0_5,cap_Hlawka330_advB3Span2Cap64p21_0_0]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p21_27_0 : ReplayLeaf 94 8 := (decodeReplayLeaf 11 1445112651034161878817189123390552425639793981095855420751080062946924338417911933583755502336285513561706552444022346080750777996967849155509346989921810454426309067008 (-55012455327065766141/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p21_27_1 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 1822962658057906464891250538452282883967338076779733640769242462506700377530580225135238874301149310840084406332935223533848419418524520642233554225604532276510546612856930411700173437980158227653410848068801614128254441663762915196133893089493248 (-45264003102141742167/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p21_27_2 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 2430477118019548825308235605694997764903712102127862460837002238071056061762546927751561444521443913408469258511371015723909154792634942041609120146066361775527926046305925768627822820556545093616199001072037228827360604633735899003552834621542528 (-1113780301793174765031/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p21_27_3 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 248073241249843700336735050336109531339254856675099817891020036578391085552368001489786935494335848355490529972878378165396378243954265679095708165055838506960460121933906386338882264792990646601848260236892215650187904964610243867609906667290881 (-447789068902615911987/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p21_27_4 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 1317547220182774658352279053350771500611820138411446996973702099939474154018712560918916425143471800799618459015059777235437380774911536002791934821692981035159534638659904222472348964341240510115889760336622134970224468407244371834166644589953281 (-563080537713293693241/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p21_27_5 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 574961787251394019084045185253538362990523560332912254029485793313609348936941461186670464735660647342373156948267141570000385633030910957464944479764425541937585216399652936685647256282681900197922878815840512023295178676096605257226995820802177 (-1127212389088515193203/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p21_27_6 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 1656188584420108800522303160712159104364975216231065751764004378245562256705929262222656296251614737373679477803401459039002381046494500896173937203087568569431331028120376937060516836626575314908655123032441806355253729026028559116109211805647109 (-2239043375232207556173/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p21_27_7 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 364400191226374479529868799634607806254464797748970678052201923461030732385091378477647370338653863503935352232480182224066889872170522608626395233638666229522254031579847330977141852996033894954113470602330925466025158390009130178362540458737925 (-541270241668068643479/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p21_27_8 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 1203913132206803021302522668580829091077170209792935653974682523274042487409835569719814128323836961809784311846635549548500365265197469415876074512538739835453911272073628689529924256210500144360418807867911876013814054212303466331357583249379589 (-565058924876600836257/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p21_27_9 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 859168867759776599262439638507397780939364756186871541333873373853999851213268085875174801150076875271905074107009619282768104335886542017866699732572988956361751228746757328711702269683456023798813184139572929264455165936304191943610518028030213 (-41979718033437249/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p21_27_10 : ReplayLeaf 94 8 := (decodeReplayLeaf 15 226814727692440290982657957016459171538651618014634258698029544313826406434580775568130437228016013654085058060131744047560248906350061094625348055515069308683572316042895851989041220123758527566218986285498293233556708860668920069 (-35345300159037785817/7812500000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p21_27_11 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 1398826513267599068904140965781498415298334126791095467630502001268564369810721410138942827090248214713972995368037247594571232024168813064444023689591658182573730434140870373226664484812317270647187790558526782734643802607484422118417464577458439 (-139095645939733509117/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p21_27_12 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 2036748577671330916204519348367231294006598877923487407500304675742782912985428836979943612246556902375220590794021462388323805208727417005002476531849912177086138248516456279026642265868056796643500303171404450715360498660864365719059628920111360 (-14144452503937207179/3125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p21_27_13 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 2068352387436974604466995312322288281627415632378510709902238235656804452872731269543802415416404681003436132694941120888618668272267384876389904723828973777931455677916882064063561382421814277031503616329457727755036834182872346111067740559286402 (-216282450769674686973/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p21_27_14 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 1626512403858057449827286192602339257583268931600379902574274795604881675917509120461611715663312373912186219022994821037442575175176958360778300670581805430873441744808161564972920853455971966468985459205366046013192675799614778230946387327430919 (-226291127736220047621/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p21_27_15 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 811068025630147396778889748556449847456143614747330694720556861144437579256803871237815401486289774069005573133034829407109422165768056958415739101259310923994924843940651138892556704203394234834981412101772366802482252525675268526970761937436934 (-431811424997983761/97656250000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p21_27_16 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 1468857230661193712037302371108280164774486775824468166127066240863544931285004600400503005410383602776472713274551975723298029633118721637057050650495645117457532149350844796547846442940289928916439680734242623924354646134325419298172973503058048 (-1104015379837866567/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p21_27_17 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 1202225369194275044242063269785864322961844802108322997492650955695085946990416832945887378445633547797045864113131520461908184661294102267819323210686331964011722166611922123785521239364186221375777109404734577493302996375328565256019886662975749 (-1099016195352091441863/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p21_27 : ChartTree 94 8 :=
  .split 1 true
    (.split 0 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p21_27_0)
          (.split 2 true
            (.leaf leaf_Hlawka330_advB3Span2Cap64p21_27_1)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p21_27_2)))
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p21_27_3)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p21_27_4)))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p21_27_5)
        (.split 2 false
          (.split 1 false
            (.split 2 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p21_27_6)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p21_27_7))
            (.split 2 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p21_27_8)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p21_27_9)))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p21_27_10))))
    (.split 0 false
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p21_27_11)
        (.split 2 false
          (.split 0 true
            (.leaf leaf_Hlawka330_advB3Span2Cap64p21_27_12)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p21_27_13))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p21_27_14)))
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p21_27_15)
        (.split 0 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p21_27_16)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p21_27_17))))

private theorem support_Hlawka330_advB3Span2Cap64p21_27 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p21_27.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p21_27_0_valid : leaf_Hlawka330_advB3Span2Cap64p21_27_0.Valid model_Hlawka330_advB3Span2Cap64p21_27 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_27) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p21_27_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p21_27_1_valid : leaf_Hlawka330_advB3Span2Cap64p21_27_1.Valid model_Hlawka330_advB3Span2Cap64p21_27 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_27) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p21_27_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p21_27_2_valid : leaf_Hlawka330_advB3Span2Cap64p21_27_2.Valid model_Hlawka330_advB3Span2Cap64p21_27 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_27) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p21_27_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p21_27_3_valid : leaf_Hlawka330_advB3Span2Cap64p21_27_3.Valid model_Hlawka330_advB3Span2Cap64p21_27 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_27) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p21_27_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p21_27_4_valid : leaf_Hlawka330_advB3Span2Cap64p21_27_4.Valid model_Hlawka330_advB3Span2Cap64p21_27 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_27) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p21_27_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p21_27_5_valid : leaf_Hlawka330_advB3Span2Cap64p21_27_5.Valid model_Hlawka330_advB3Span2Cap64p21_27 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_27) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p21_27_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p21_27_6_valid : leaf_Hlawka330_advB3Span2Cap64p21_27_6.Valid model_Hlawka330_advB3Span2Cap64p21_27 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_27) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p21_27_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p21_27_7_valid : leaf_Hlawka330_advB3Span2Cap64p21_27_7.Valid model_Hlawka330_advB3Span2Cap64p21_27 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_27) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p21_27_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p21_27_8_valid : leaf_Hlawka330_advB3Span2Cap64p21_27_8.Valid model_Hlawka330_advB3Span2Cap64p21_27 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_27) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p21_27_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p21_27_9_valid : leaf_Hlawka330_advB3Span2Cap64p21_27_9.Valid model_Hlawka330_advB3Span2Cap64p21_27 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_27) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p21_27_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p21_27_10_valid : leaf_Hlawka330_advB3Span2Cap64p21_27_10.Valid model_Hlawka330_advB3Span2Cap64p21_27 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_27) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p21_27_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p21_27_11_valid : leaf_Hlawka330_advB3Span2Cap64p21_27_11.Valid model_Hlawka330_advB3Span2Cap64p21_27 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_27) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p21_27_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p21_27_12_valid : leaf_Hlawka330_advB3Span2Cap64p21_27_12.Valid model_Hlawka330_advB3Span2Cap64p21_27 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_27) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p21_27_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p21_27_13_valid : leaf_Hlawka330_advB3Span2Cap64p21_27_13.Valid model_Hlawka330_advB3Span2Cap64p21_27 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_27) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p21_27_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p21_27_14_valid : leaf_Hlawka330_advB3Span2Cap64p21_27_14.Valid model_Hlawka330_advB3Span2Cap64p21_27 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_27) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p21_27_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p21_27_15_valid : leaf_Hlawka330_advB3Span2Cap64p21_27_15.Valid model_Hlawka330_advB3Span2Cap64p21_27 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_27) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p21_27_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p21_27_16_valid : leaf_Hlawka330_advB3Span2Cap64p21_27_16.Valid model_Hlawka330_advB3Span2Cap64p21_27 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_27) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 1 false true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p21_27_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p21_27_17_valid : leaf_Hlawka330_advB3Span2Cap64p21_27_17.Valid model_Hlawka330_advB3Span2Cap64p21_27 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p21_27) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 1 false true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p21_27_17 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p21_27 : tree_Hlawka330_advB3Span2Cap64p21_27.Valid model_Hlawka330_advB3Span2Cap64p21_27 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p21_27_0_valid,⟨leaf_Hlawka330_advB3Span2Cap64p21_27_1_valid,leaf_Hlawka330_advB3Span2Cap64p21_27_2_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p21_27_3_valid,leaf_Hlawka330_advB3Span2Cap64p21_27_4_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p21_27_5_valid,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p21_27_6_valid,leaf_Hlawka330_advB3Span2Cap64p21_27_7_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p21_27_8_valid,leaf_Hlawka330_advB3Span2Cap64p21_27_9_valid⟩⟩,leaf_Hlawka330_advB3Span2Cap64p21_27_10_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p21_27_11_valid,⟨⟨leaf_Hlawka330_advB3Span2Cap64p21_27_12_valid,leaf_Hlawka330_advB3Span2Cap64p21_27_13_valid⟩,leaf_Hlawka330_advB3Span2Cap64p21_27_14_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p21_27_15_valid,⟨leaf_Hlawka330_advB3Span2Cap64p21_27_16_valid,leaf_Hlawka330_advB3Span2Cap64p21_27_17_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_27 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p21_27.orders model_Hlawka330_advB3Span2Cap64p21_27.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p21_27,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p21_27.orders model_Hlawka330_advB3Span2Cap64p21_27.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p21_27.orders model_Hlawka330_advB3Span2Cap64p21_27.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p21_27.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p21_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p21_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p21_27_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p21_27_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p21_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p21_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p21_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p21_0_0_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p21_27.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p21_27.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p21_27,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p21_27.signs i (model_Hlawka330_advB3Span2Cap64p21_27.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p21_27 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p21_27,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p21_27 valid_Hlawka330_advB3Span2Cap64p21_27
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (69/20 : ℝ)≤p) (hb : p≤(7/2 : ℝ))
    (i : Fin 28) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 28 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,2,1],![1,0,2]]]
    let S : Fin 28 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![true,false,false]],![![true,true,true],![false,false,true],![false,false,false]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![true,true,true],![true,true,true]]]
    OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_4 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_5 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_6 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_7 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_8 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_9 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_10 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_11 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_12 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_13 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_14 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_15 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_16 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_17 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_18 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_19 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_20 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_21 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_22 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_23 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_24 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_25 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_26 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p21_27 p ha hb X h

#print axioms solution
