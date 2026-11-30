-- Prove2me | solution 1 for Hlawka350.advB4Span17p2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:25:29.998508+00:00
-- url     : https://prove2.me/submissions/98f72e1a-d22b-4f19-b9fe-c90bf680665b

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerB4Span17N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10213671495644, 10213671495647), (10428541745022, 10428541745025), (10644599157107, 10644599157110),
  (10861832424766, 10861832424769), (11080230513726, 11080230513729), (11299782652114, 11299782652117), (11520478320552, 11520478320555),
  (11742307242755, 11742307242758), (11965259376601, 11965259376604), (12189324905660, 12189324905663), (12414494231127, 12414494231130),
  (12640757964154, 12640757964157), (12868106918549, 12868106918552), (13096532103819, 13096532103822), (13326024718541, 13326024718544),
  (13556576144034, 13556576144037), (13788177938327, 13788177938330), (14020821830387, 14020821830390), (14254499714620, 14254499714623),
  (14489203645595, 14489203645598), (14724925833011, 14724925833014), (14961658636872, 14961658636875), (15199394562870, 15199394562873),
  (15438126257964, 15438126257967), (15677846506131, 15677846506134), (15918548224307, 15918548224310), (16160224458477, 16160224458480),
  (16402868379934, 16402868379937), (16646473281675, 16646473281678), (16891032574952, 16891032574955), (17136539785939, 17136539785942),
  (17382988552544, 17382988552547), (17630372621331, 17630372621334), (17878685844562, 17878685844565), (18127922177347, 18127922177350),
  (18378075674903, 18378075674906), (18629140489904, 18629140489907), (18881110869939, 18881110869942), (19133981155050, 19133981155053),
  (19387745775362, 19387745775365), (19642399248796, 19642399248799), (19897936178861, 19897936178864), (20154351252519, 20154351252522),
  (20411639238128, 20411639238131), (20669794983452, 20669794983455), (20928813413733, 20928813413736), (21188689529835, 21188689529838),
  (21449418406444, 21449418406447), (21710995190325, 21710995190328), (21973415098640, 21973415098643), (22236673417317, 22236673417320),
  (22500765499472, 22500765499475), (22765686763875, 22765686763878), (23031432693473, 23031432693476), (23297998833953, 23297998833956),
  (23565380792347, 23565380792350), (23833574235686, 23833574235689), (24102574889689, 24102574889692), (24372378537491, 24372378537494),
  (24642981018414, 24642981018417), (24914378226768, 24914378226771), (25186566110689, 25186566110692), (25459540671016, 25459540671019),
  (25733297960187, 25733297960190)
]

def supportGridAdverse375BLowerB4Span17N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerB4Span17N64[i.val]!⟩

theorem supportGridValidAdverse375BLowerB4Span17N64 : supportGridAdverse375BLowerB4Span17N64.Valid (15/11:ℚ) (15/11:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (37/10 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2060337413637/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (279353823597/2000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12060337413637/10000000000000 : ℝ) ^ (37/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12060337413637/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(37/10:ℚ)) ⟨12060337413637, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6728553265811/5000000000000 : ℝ) ^ (37/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6728553265811/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(37/10:ℚ)) ⟨6728553265811, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (37/10 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(134953/100000:ℚ),(1978521/1000000:ℚ),(743101/1000000:ℚ),(2060337413637/10000000000000:ℚ),(279353823597/2000000000000:ℚ)⟩
private def cap_adv350B4Span17_2_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000002523/5000000000000:ℚ),(4047423/100000000:ℚ),(4047423/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_2_0_valid : cap_adv350B4Span17_2_0.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_2_0) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_2_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000013637/10000000000000:ℚ),(10301687/50000000:ℚ),(4047423/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_2_1_valid : cap_adv350B4Span17_2_1.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_2_1) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_2_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(1486373/4000000:ℚ),(3841571/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_2_2_valid : cap_adv350B4Span17_2_2.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_2_2) (p:=(37/10:ℚ)) (caps:=![⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_2_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(3963299/20000000:ℚ),(1486373/4000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_2_3_valid : cap_adv350B4Span17_2_3.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_2_3) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_2_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(3841571/100000000:ℚ),(1486373/4000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_2_4_valid : cap_adv350B4Span17_2_4.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_2_4) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_2_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1363061561117/2000000000000:ℚ),(35791419/100000000:ℚ),(35791419/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_2_5_valid : cap_adv350B4Span17_2_5.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_2_5) (p:=(37/10:ℚ)) (caps:=![⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B4Span17_2 : ChartReplay 64 52 6 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![true,true,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 112926889840669950079049916765173182528047270036648437860497126556683494810059938982461847731764164304161970443853222959901194421503462353012949941078746355452905171867822744734628430068073521172460480359630463529878380425700984664641915488966135883144356630840552860737221439850457235742406715482845153703859260076153662362573280945181330657454160586124332193233801529411117164027118919237144201119854363195005519200927873490241666842481182634031999091915035889596238814138103818849975462638549683485920450557787688563726374818085388684512746164579746051284822158397712195140969792795373429776429424495814380953436170024883641280202150123331726148338997424183623120637603786498127154051107021930029605039088574837157105016625317337870526886077787747903509828565038479554724914338151903451534744301140210765075959789769885365102846194300352164962669107007725937793666989693383867274346461925270297072315664793568610432924209941798349961081937549414928490009085223744457422536537585558256134205679614455304137971584902323140466838660292483840293657673349943178954972140806357128696314619271644396501151525519297977559167565712246479730393806341069685605620497223965654224235736781479808655488890989795605595144445580336449360448008242544631385809161558846449924257250594543091679017948482148458582438722134169006933888511803097055959175846306326897 j.val
  caps := ![cap_adv350B4Span17_2_0,cap_adv350B4Span17_2_1,cap_adv350B4Span17_2_2,cap_adv350B4Span17_2_3,cap_adv350B4Span17_2_4,cap_adv350B4Span17_2_5]
  extra := asRow 0 0

private def leaf_adv350B4Span17_2_0 : ReplayLeaf 52 6 := (decodeReplayLeaf 16 433120357267663766022354846767709770368527763993483162409866651241101699775961380533985942027557700897519500570432235791116663256528705603438768345518545577140210282742212639582108991291739415885889403192344510107534396232067408016308058484576512 (-2505427854103041550851/500000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_2_1 : ReplayLeaf 52 6 := (decodeReplayLeaf 16 1017699999258895781214806417425559500129942652055986467145106962065981010395041458003707007544252125326490730323640351011536399437834497781971381289423458814522060483272410458262552056189613513384825807823767886238039227740164273741645219058843906 (-636055031123122952751/125000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_2_2 : ReplayLeaf 52 6 := (decodeReplayLeaf 16 1245049285355151008120839396404454086732965397674831311495215215188273232081771908818100943754008852454129900068072421660587560875997801667016951804970056788828133353110725454989454370968688177397517143777103068764666360535241460429087870728438018 (-2511305169907275059577/500000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_2_3 : ReplayLeaf 52 6 := (decodeReplayLeaf 16 435363649232631227296233174833346919184818470350820003016476547940103111433803356013610990995997415352204818431660856342763002095685025346881269734618708831123408507952339970027071783929079732225425230694732506614688858404721850445134376223961345 (-1247723453042847030141/250000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_2_4 : ReplayLeaf 52 6 := (decodeReplayLeaf 16 1739872530209790303837489366629977912287638560764360861954619346224455891865311762983333100326471329758765696909913393850846602542687583986726897747487247293899192273117020686687973772059231162852756435312975971459839116556767549280037761143963904 (-19173883258289935959/3906250000000000000:ℚ) true)
private def leaf_adv350B4Span17_2_5 : ReplayLeaf 52 6 := (decodeReplayLeaf 16 737458095208116161529259605393201926434760186017976591928873065781727461169508362542804516015484491452945728306218991571408661783451372740227657080914744894175645441526690463805667612292500633114350324669286235563376578717286358470412101379625218 (-500993262161254597341/100000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_2_6 : ReplayLeaf 52 6 := (decodeReplayLeaf 16 362364805867669481746537527685422400661768035244105055361252025295504307596663034714465072389980709424529152971678664537180272576268020658161733766401552647440101020503381415515964931724196060442838850619426392875296628972140517490052176193355905 (-3899444235304135449/781250000000000000:ℚ) true)
private def leaf_adv350B4Span17_2_7 : ReplayLeaf 52 6 := (decodeReplayLeaf 16 899819427966435164913328248944423455240049127360076226436413313640992404092336886628165778791767063039461213367589850041118772157215694318661054825780950513959547386342090397508283009862345535081616811192768799311772441911417702141550578920022277 (-632103124060217716041/125000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_2_8 : ReplayLeaf 52 6 := (decodeReplayLeaf 16 566542012495588713449057401184097597485254690410562840126763061778941140463949474702213040471466619156508715301195637641438280539838863053208220228573589368304013771893962955834889995048221455020425363072930333154400822499999804884736352805949569 (-1264293259691492268447/250000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_2_9 : ReplayLeaf 52 6 := (decodeReplayLeaf 16 609987382392222860087176533738547086127081992822484705393367754131431106562629561399318662359693429080857116940769345201601093188253266660875736391469628844940343546134508384969554617517554874968612668310803536356601074199006299178474778317193477 (-1273921739739440887881/250000000000000000000:ℚ) true)

private def tree_adv350B4Span17_2 : ChartTree 52 6 :=
  .split 0 true
    (.split 1 true
      (.split 0 false
        (.leaf leaf_adv350B4Span17_2_0)
        (.split 2 true
          (.leaf leaf_adv350B4Span17_2_1)
          (.leaf leaf_adv350B4Span17_2_2)))
      (.split 1 false
        (.leaf leaf_adv350B4Span17_2_3)
        (.split 0 false
          (.leaf leaf_adv350B4Span17_2_4)
          (.leaf leaf_adv350B4Span17_2_5))))
    (.split 0 false
      (.leaf leaf_adv350B4Span17_2_6)
      (.split 2 true
        (.split 2 false
          (.leaf leaf_adv350B4Span17_2_7)
          (.leaf leaf_adv350B4Span17_2_8))
        (.leaf leaf_adv350B4Span17_2_9)))

private theorem support_adv350B4Span17_2 : ∀ j, ((model_adv350B4Span17_2.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_2_0_valid : leaf_adv350B4Span17_2_0.Valid model_adv350B4Span17_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false) leaf_adv350B4Span17_2_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_2_1_valid : leaf_adv350B4Span17_2_1.Valid model_adv350B4Span17_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false) leaf_adv350B4Span17_2_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_2_2_valid : leaf_adv350B4Span17_2_2.Valid model_adv350B4Span17_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true true) leaf_adv350B4Span17_2_2 (by decide +kernel)
private theorem leaf_adv350B4Span17_2_3_valid : leaf_adv350B4Span17_2_3.Valid model_adv350B4Span17_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false) leaf_adv350B4Span17_2_3 (by decide +kernel)
private theorem leaf_adv350B4Span17_2_4_valid : leaf_adv350B4Span17_2_4.Valid model_adv350B4Span17_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false) leaf_adv350B4Span17_2_4 (by decide +kernel)
private theorem leaf_adv350B4Span17_2_5_valid : leaf_adv350B4Span17_2_5.Valid model_adv350B4Span17_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true) leaf_adv350B4Span17_2_5 (by decide +kernel)
private theorem leaf_adv350B4Span17_2_6_valid : leaf_adv350B4Span17_2_6.Valid model_adv350B4Span17_2 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_2) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false false) leaf_adv350B4Span17_2_6 (by decide +kernel)
private theorem leaf_adv350B4Span17_2_7_valid : leaf_adv350B4Span17_2_7.Valid model_adv350B4Span17_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 2 false false) leaf_adv350B4Span17_2_7 (by decide +kernel)
private theorem leaf_adv350B4Span17_2_8_valid : leaf_adv350B4Span17_2_8.Valid model_adv350B4Span17_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 2 false true) leaf_adv350B4Span17_2_8 (by decide +kernel)
private theorem leaf_adv350B4Span17_2_9_valid : leaf_adv350B4Span17_2_9.Valid model_adv350B4Span17_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 2 true true) leaf_adv350B4Span17_2_9 (by decide +kernel)

private theorem valid_adv350B4Span17_2 : tree_adv350B4Span17_2.Valid model_adv350B4Span17_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350B4Span17_2_0_valid,⟨leaf_adv350B4Span17_2_1_valid,leaf_adv350B4Span17_2_2_valid⟩⟩,⟨leaf_adv350B4Span17_2_3_valid,⟨leaf_adv350B4Span17_2_4_valid,leaf_adv350B4Span17_2_5_valid⟩⟩⟩,⟨leaf_adv350B4Span17_2_6_valid,⟨⟨leaf_adv350B4Span17_2_7_valid,leaf_adv350B4Span17_2_8_valid⟩,leaf_adv350B4Span17_2_9_valid⟩⟩⟩

theorem middlePrimal_replay_adv350B4Span17_2 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![true,true,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_2.orders model_adv350B4Span17_2.signs := by
    simpa only [model_adv350B4Span17_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_2.orders model_adv350B4Span17_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_2.orders model_adv350B4Span17_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_2.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_2_0_valid
    · exact cap_adv350B4Span17_2_1_valid
    · exact cap_adv350B4Span17_2_2_valid
    · exact cap_adv350B4Span17_2_3_valid
    · exact cap_adv350B4Span17_2_4_valid
    · exact cap_adv350B4Span17_2_5_valid
  have hExtra : model_adv350B4Span17_2.extra.eval (chartPoint p X)≤model_adv350B4Span17_2.extra.bound := by
    simp only [model_adv350B4Span17_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_2.signs i (model_adv350B4Span17_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_2 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_2 valid_adv350B4Span17_2
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (37/10 : ℝ)≤p) (hb : p≤(15/4 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![2,1,0]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,true,true]]]
    OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B4Span17_2 p ha hb X h

#print axioms solution
