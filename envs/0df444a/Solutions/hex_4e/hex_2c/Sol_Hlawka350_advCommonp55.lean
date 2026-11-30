-- Prove2me | solution 1 for Hlawka350.advCommonp55
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:42:36.241453+00:00
-- url     : https://prove2.me/submissions/bd51472d-48c6-4638-b3a9-cd880f0681f0

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerCommonN64 : Array (ℕ × ℕ) := #[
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

def supportGridAdverse375BLowerCommonN64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerCommonN64[i.val]!⟩

theorem supportGridValidAdverse375BLowerCommonN64 : supportGridAdverse375BLowerCommonN64.Valid (15/11:ℚ) (15/11:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (7/2 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1095068271023/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1497244524377/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6095068271023/5000000000000 : ℝ) ^ (7/2 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6095068271023/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(7/2:ℚ)) ⟨6095068271023, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13687381066423/10000000000000 : ℝ) ^ (7/2 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13687381066423/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(7/2:ℚ)) ⟨13687381066423, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (7/2 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(127327/100000:ℚ),(52143/25000:ℚ),(730599/1000000:ℚ),(1095068271023/5000000000000:ℚ),(1497244524377/10000000000000:ℚ)⟩
private def cap_adv350Common_238_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_238_0_valid : cap_adv350Common_238_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_238_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_238_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_238_1_valid : cap_adv350Common_238_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_238_1) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_238_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_238_2_valid : cap_adv350Common_238_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_238_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_238_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(10483721/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_238_3_valid : cap_adv350Common_238_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_238_3) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_238_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_238_4_valid : cap_adv350Common_238_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_238_4) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_238_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_238_5_valid : cap_adv350Common_238_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_238_5) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_238_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_238_6_valid : cap_adv350Common_238_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_238_6) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_238_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_238_7_valid : cap_adv350Common_238_7.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_238_7) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_238 : ChartReplay 64 60 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![true,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 123060901864573096875059227429308382985057838222676812657532864137356418982521881301686492992422339740787223315525774647940579005208502245388002183990952700939302058949220068182252337630659968099131572336114072096592702924458693811057625871348964814858785594979154125820545552514260134467809279182622972924860628194708700264882744996769792929992410224532144782038893272753584102064330438162709222408793644864634251438235812477693901481175436078559537039053447945207567811002184731622875654979480666253921799096268463218654653545223928166161616507195467131203383713525799671168247965254801314832674339656097123960642618416730092394369315225413339574812546441996729300166478641744535469153228739098822144932943121588995429422183131296997916254539199540994329052900696955345128476350076338150521524970365222157180782611651862659777153690255918233886958340344029546073375384258587588938059317538770256561144344339587031296020049335344501999237327733685403350062583071390325842459221554181003141727280168192785907241625046541655860423637374134492922685933197823365488191216443007041919244978544991653809913330777207492523120218004987851269920734347571731080475299991913960584068140904695964820087764825260467236709013919807924563357754591339677199507597983131342241297144606254878416174218308041041001030049066014229610344418192653225994957141161706133358010931842061033126975751314223150091405173765487398839348079585871176856463578733821128910512076040461033687784199390631796354009121367143557176514991479191282761790808128963883225792933122671434931736998 j.val
  caps := ![cap_adv350Common_238_0,cap_adv350Common_238_1,cap_adv350Common_238_2,cap_adv350Common_238_3,cap_adv350Common_238_4,cap_adv350Common_238_5,cap_adv350Common_238_6,cap_adv350Common_238_7]
  extra := asRow 0 0

private def leaf_adv350Common_238_0 : ReplayLeaf 60 8 := (decodeReplayLeaf 16 158633444564155381475844216483975663439788282350632173589446808660696876519990136758639411837300603050756372224473263898434661231211639679874415702889942609365370060520145491990717719285954988006354869556601021398084924841401350703377581798703360 (-2261358115600421359251/500000000000000000000:ℚ) true)
private def leaf_adv350Common_238_1 : ReplayLeaf 60 8 := (decodeReplayLeaf 16 1474371756737980146736203597025365391943187718682371725600435482348188118725573806099528080353393186314974167852726680766214732056973144057687731852457750913915842302898016920077879584384958037194333746537849788695040995788611300702449398673670401 (-46387402671423037869/10000000000000000000:ℚ) true)
private def leaf_adv350Common_238_2 : ReplayLeaf 60 8 := (decodeReplayLeaf 16 1254726892474152391921753138550962338665878643714548500792864766732698015359543279337375483597297978519006582775678130554866159432804395982409391641700339161748862229815283377054213173659774726271524782937653166636581308351457362009005834254778625 (-1156755829389488259/250000000000000000:ℚ) true)
private def leaf_adv350Common_238_3 : ReplayLeaf 60 8 := (decodeReplayLeaf 16 382930212631376886452627869785793781553925095975328897327625150308382732042308305774329849016474750569940710379971745272144875206012311551881599162140603637714882729561099416660098929058688986497537640181754796308983690585614276630127143053615234 (-287935924026297006429/62500000000000000000:ℚ) true)
private def leaf_adv350Common_238_4 : ReplayLeaf 60 8 := (decodeReplayLeaf 16 635908845702210106303505339451862677891162494608896869065714648297359065617209224530273421240375766626440378962259428579974078965810681503649532151777361731422252016536064352499118096670876424579839532491506179778876779557794380016875507698884737 (-2287355361699060063027/500000000000000000000:ℚ) true)
private def leaf_adv350Common_238_5 : ReplayLeaf 60 8 := (decodeReplayLeaf 16 1564693710895593259969866703094033782941519998440967238738824908264004981491776308937244516939206696586136444010118637271414625699221701433291396296812810017559520677151137946731493893617782964989901845518606040324767524259639502069536625368322309 (-2311572194778917894169/500000000000000000000:ℚ) true)
private def leaf_adv350Common_238_6 : ReplayLeaf 60 8 := (decodeReplayLeaf 16 1041442011632723934316946533032321298703624244013308943045443855051424749705706421949343361742270240724121017281973328770975800761587050550982670408684008691447782464947329735125291353765464167449248998536050183701139073399613089283506171139125509 (-2206853410107230196789/500000000000000000000:ℚ) true)
private def leaf_adv350Common_238_7 : ReplayLeaf 60 8 := (decodeReplayLeaf 16 3016000648710072949125148399899377003732843899587005207393821431055043663495259414822369096783602892951448451980610760839968301879295280060962352922117041586415257742150187931087825862425572511282818661090589348357362030529704001642047616742134021 (-1153858315119847376181/250000000000000000000:ℚ) true)
private def leaf_adv350Common_238_8 : ReplayLeaf 60 8 := (decodeReplayLeaf 16 1298882900799585145530928631898622279170095471409381268447426616866788919627485619673290640476634716480302690825220793602429076098438710205049929698277346491505901313746596589036854080504052409321480005234580102568102024116898203867227216819466501 (-2319447329812244707719/500000000000000000000:ℚ) true)
private def leaf_adv350Common_238_9 : ReplayLeaf 60 8 := (decodeReplayLeaf 16 430776341819055387384389849291592036068242616380216397921879673494813010467723694552957842830178556040615405158263643495625783385501494442814212467353907036630299192322715616786633504980506482679886148327306534252815807471726575745507951967342848 (-1140873406478227058151/250000000000000000000:ℚ) true)
private def leaf_adv350Common_238_10 : ReplayLeaf 60 8 := (decodeReplayLeaf 16 1054227694885388337189193595204001877279625154029419614755696701047532451403451952040730538068718967423653536176939721889264623275460629246915907572987457515772668919374385157054790550636501217761825997189748829122433016084733761628531248449101954 (-1158851365203450572709/250000000000000000000:ℚ) true)
private def leaf_adv350Common_238_11 : ReplayLeaf 60 8 := (decodeReplayLeaf 16 540280246027141912886677973750077487815215560934480197062562287045965125613586540745657649246987558556026124195434835030241106020743778474492295742726982461822147158328890994973382226227810333589873353493266175047767028334749977137943791655174274 (-462449760516236511237/100000000000000000000:ℚ) true)
private def leaf_adv350Common_238_12 : ReplayLeaf 60 8 := (decodeReplayLeaf 16 538053389675874026439004972660548975702595599219353399338482241967544245463643436365977958834747961717461240915809229635542113549449581815535616716664413444284868090077371645372212652727318242806767681837543264450028598729022738035920161485316358 (-229882641836785754037/50000000000000000000:ℚ) true)
private def leaf_adv350Common_238_13 : ReplayLeaf 60 8 := (decodeReplayLeaf 16 773041303055894667307799322918237644889885597700644172080534841945361519112646050330583081840095597914508563925308830026276190746974035105067865163008889079312055807588894177734398036929453899713597387834563133185237749933957810493051559555330178 (-2318337383713773583281/500000000000000000000:ℚ) true)
private def leaf_adv350Common_238_14 : ReplayLeaf 60 8 := (decodeReplayLeaf 16 953785778573174106935680858839473927447200325414431613551023188791702653807355295261943718926432587475730289777147741771549568882938154776475265990057538399395850811871191208756963554083734119056032200543994401611889686858892970062956001921421575 (-578973110719292129997/125000000000000000000:ℚ) true)

private def tree_adv350Common_238 : ChartTree 60 8 :=
  .split 1 false
    (.split 0 true
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv350Common_238_0)
          (.split 2 false
            (.leaf leaf_adv350Common_238_1)
            (.leaf leaf_adv350Common_238_2)))
        (.leaf leaf_adv350Common_238_3))
      (.split 0 false
        (.leaf leaf_adv350Common_238_4)
        (.split 2 true
          (.split 1 true
            (.leaf leaf_adv350Common_238_5)
            (.leaf leaf_adv350Common_238_6))
          (.split 2 false
            (.leaf leaf_adv350Common_238_7)
            (.leaf leaf_adv350Common_238_8)))))
    (.split 0 true
      (.split 1 true
        (.split 2 false
          (.split 0 false
            (.leaf leaf_adv350Common_238_9)
            (.leaf leaf_adv350Common_238_10))
          (.split 2 true
            (.leaf leaf_adv350Common_238_11)
            (.leaf leaf_adv350Common_238_12)))
        (.leaf leaf_adv350Common_238_13))
      (.leaf leaf_adv350Common_238_14))

private theorem support_adv350Common_238 : ∀ j, ((model_adv350Common_238.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_238_0_valid : leaf_adv350Common_238_0.Valid model_adv350Common_238 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_238) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) leaf_adv350Common_238_0 (by decide +kernel)
private theorem leaf_adv350Common_238_1_valid : leaf_adv350Common_238_1.Valid model_adv350Common_238 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_238) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false) leaf_adv350Common_238_1 (by decide +kernel)
private theorem leaf_adv350Common_238_2_valid : leaf_adv350Common_238_2.Valid model_adv350Common_238 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_238) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true) leaf_adv350Common_238_2 (by decide +kernel)
private theorem leaf_adv350Common_238_3_valid : leaf_adv350Common_238_3.Valid model_adv350Common_238 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_238) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_adv350Common_238_3 (by decide +kernel)
private theorem leaf_adv350Common_238_4_valid : leaf_adv350Common_238_4.Valid model_adv350Common_238 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_238) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false false) leaf_adv350Common_238_4 (by decide +kernel)
private theorem leaf_adv350Common_238_5_valid : leaf_adv350Common_238_5.Valid model_adv350Common_238 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_238) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 true false) leaf_adv350Common_238_5 (by decide +kernel)
private theorem leaf_adv350Common_238_6_valid : leaf_adv350Common_238_6.Valid model_adv350Common_238 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_238) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 true true) leaf_adv350Common_238_6 (by decide +kernel)
private theorem leaf_adv350Common_238_7_valid : leaf_adv350Common_238_7.Valid model_adv350Common_238 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_238) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 2 true true).bisect 2 false false) leaf_adv350Common_238_7 (by decide +kernel)
private theorem leaf_adv350Common_238_8_valid : leaf_adv350Common_238_8.Valid model_adv350Common_238 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 2 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_238) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 2 true true).bisect 2 false true) leaf_adv350Common_238_8 (by decide +kernel)
private theorem leaf_adv350Common_238_9_valid : leaf_adv350Common_238_9.Valid model_adv350Common_238 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_238) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false) leaf_adv350Common_238_9 (by decide +kernel)
private theorem leaf_adv350Common_238_10_valid : leaf_adv350Common_238_10.Valid model_adv350Common_238 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_238) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true) leaf_adv350Common_238_10 (by decide +kernel)
private theorem leaf_adv350Common_238_11_valid : leaf_adv350Common_238_11.Valid model_adv350Common_238 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_238) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false true).bisect 2 true false) leaf_adv350Common_238_11 (by decide +kernel)
private theorem leaf_adv350Common_238_12_valid : leaf_adv350Common_238_12.Valid model_adv350Common_238 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_238) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false true).bisect 2 true true) leaf_adv350Common_238_12 (by decide +kernel)
private theorem leaf_adv350Common_238_13_valid : leaf_adv350Common_238_13.Valid model_adv350Common_238 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_238) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true true) leaf_adv350Common_238_13 (by decide +kernel)
private theorem leaf_adv350Common_238_14_valid : leaf_adv350Common_238_14.Valid model_adv350Common_238 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_238) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true) leaf_adv350Common_238_14 (by decide +kernel)

private theorem valid_adv350Common_238 : tree_adv350Common_238.Valid model_adv350Common_238 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_238_0_valid,⟨leaf_adv350Common_238_1_valid,leaf_adv350Common_238_2_valid⟩⟩,leaf_adv350Common_238_3_valid⟩,⟨leaf_adv350Common_238_4_valid,⟨⟨leaf_adv350Common_238_5_valid,leaf_adv350Common_238_6_valid⟩,⟨leaf_adv350Common_238_7_valid,leaf_adv350Common_238_8_valid⟩⟩⟩⟩,⟨⟨⟨⟨leaf_adv350Common_238_9_valid,leaf_adv350Common_238_10_valid⟩,⟨leaf_adv350Common_238_11_valid,leaf_adv350Common_238_12_valid⟩⟩,leaf_adv350Common_238_13_valid⟩,leaf_adv350Common_238_14_valid⟩⟩

theorem middlePrimal_replay_adv350Common_238 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![true,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_238.orders model_adv350Common_238.signs := by
    simpa only [model_adv350Common_238,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_238.orders model_adv350Common_238.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_238.orders model_adv350Common_238.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_238.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_238_0_valid
    · exact cap_adv350Common_238_1_valid
    · exact cap_adv350Common_238_2_valid
    · exact cap_adv350Common_238_3_valid
    · exact cap_adv350Common_238_4_valid
    · exact cap_adv350Common_238_5_valid
    · exact cap_adv350Common_238_6_valid
    · exact cap_adv350Common_238_7_valid
  have hExtra : model_adv350Common_238.extra.eval (chartPoint p X)≤model_adv350Common_238.extra.bound := by
    simp only [model_adv350Common_238,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_238.signs i (model_adv350Common_238.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_238 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_238,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_238 valid_adv350Common_238
private def cap_adv350Common_239_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_239_1_valid : cap_adv350Common_239_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_239_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_239 : ChartReplay 64 27 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 423852029336054475710939131633758542604443863136171918637106952864246135783426610032397472740764089067506488935478258310270154016318212310321975526325930739735754835812403263292598234006400833371103977228414013952918877380874489105353414081807901528368487266089462644804472171366980137037011673043489678216381174968481140332065141199289931665233911313860689891516672462999909885397284693252833071542122392845765195082961414438863945794480955664672577326857860847729786190493367044991276624832222069045208938066338593998537794111715937448668202543984860318080370952753261983524674833821555071447273956478746874889688948570393654611544780658558498214017009701185893750436859651614239237674131728381583 j.val
  caps := ![cap_adv350Common_238_0,cap_adv350Common_239_1,cap_adv350Common_238_1,cap_adv350Common_238_6,cap_adv350Common_238_4,cap_adv350Common_238_3,cap_adv350Common_238_5,cap_adv350Common_238_7]
  extra := asRow 0 0

private def leaf_adv350Common_239_0 : ReplayLeaf 27 8 := (decodeReplayLeaf 16 222533000827510962995718546678792238328141229799308990611652527436837989031696653775975060048436700013660612189788182794259688385344230097937983881914919832322298528888186870940184717440268862743449699848418754675771810633203027863856957435355392 (-1128537671006490458433/250000000000000000000:ℚ) true)
private def leaf_adv350Common_239_1 : ReplayLeaf 27 8 := (decodeReplayLeaf 16 2479078191466300497278590310853703042502726201845801191466144818967248963847993401427127272839652809705893523215602154584643831996675278542877930545877903902830219185259355297849158542911789398562741660271806170617609259397689713971283293274271874 (-1136232273258184158699/250000000000000000000:ℚ) true)
private def leaf_adv350Common_239_2 : ReplayLeaf 27 8 := (decodeReplayLeaf 16 531644359881689690503150103375328959815868026844498345789238170816763780107252764146750978061648908190013496344677917707380176052086374994895861956231765907647544802989599679050130650524086651192346842347095897518767776867951431740939469906509954 (-570849087147193927881/125000000000000000000:ℚ) true)
private def leaf_adv350Common_239_3 : ReplayLeaf 27 8 := (decodeReplayLeaf 16 903500744965875259757495533119950237415885912740428175915319989117911476944171256256915385223913380176830821352857807241427552410673309534690937267954210004758744210167793460826788835216616751726553893316584418907124894468657927600832078789410946 (-575105191502675908299/125000000000000000000:ℚ) true)
private def leaf_adv350Common_239_4 : ReplayLeaf 27 8 := (decodeReplayLeaf 16 1261065777882134339395038260103263548694644567623842694992752391296000264721853591216243940907209000069717014607253806243216460194353588318538458234803290153369697539586946822767589265473207861620133680871512668949254873947502844632244219499921538 (-22871780985457713/5000000000000000:ℚ) true)
private def leaf_adv350Common_239_5 : ReplayLeaf 27 8 := (decodeReplayLeaf 16 635695000395592703044509903176012877231953143420348623521827151176333633904273281516028187214825746696473912172219617731409769266998284592851645085187520436892611363943712989434751518099084926856097023932991341950322045227037603560142161025511554 (-2273257973149678362987/500000000000000000000:ℚ) true)
private def leaf_adv350Common_239_6 : ReplayLeaf 27 8 := (decodeReplayLeaf 16 1669389377618152477518164090583489359379507344169976664830040169399918174424743560532994000086493620543644341386677698486940233296848578777348603457643364995679230717279630618453159466545927116123971904665998550273802421976400339295751005164011650 (-2296670755201035316629/500000000000000000000:ℚ) true)

private def tree_adv350Common_239 : ChartTree 27 8 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv350Common_239_0)
          (.leaf leaf_adv350Common_239_1))
        (.leaf leaf_adv350Common_239_2))
      (.split 0 false
        (.leaf leaf_adv350Common_239_3)
        (.split 1 true
          (.leaf leaf_adv350Common_239_4)
          (.leaf leaf_adv350Common_239_5))))
    (.leaf leaf_adv350Common_239_6)

private theorem support_adv350Common_239 : ∀ j, ((model_adv350Common_239.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_239_0_valid : leaf_adv350Common_239_0.Valid model_adv350Common_239 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_239) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_adv350Common_239_0 (by decide +kernel)
private theorem leaf_adv350Common_239_1_valid : leaf_adv350Common_239_1.Valid model_adv350Common_239 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_239) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_adv350Common_239_1 (by decide +kernel)
private theorem leaf_adv350Common_239_2_valid : leaf_adv350Common_239_2.Valid model_adv350Common_239 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_239) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_adv350Common_239_2 (by decide +kernel)
private theorem leaf_adv350Common_239_3_valid : leaf_adv350Common_239_3.Valid model_adv350Common_239 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_239) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv350Common_239_3 (by decide +kernel)
private theorem leaf_adv350Common_239_4_valid : leaf_adv350Common_239_4.Valid model_adv350Common_239 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_239) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false) leaf_adv350Common_239_4 (by decide +kernel)
private theorem leaf_adv350Common_239_5_valid : leaf_adv350Common_239_5.Valid model_adv350Common_239 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_239) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true) leaf_adv350Common_239_5 (by decide +kernel)
private theorem leaf_adv350Common_239_6_valid : leaf_adv350Common_239_6.Valid model_adv350Common_239 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_239) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv350Common_239_6 (by decide +kernel)

private theorem valid_adv350Common_239 : tree_adv350Common_239.Valid model_adv350Common_239 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_239_0_valid,leaf_adv350Common_239_1_valid⟩,leaf_adv350Common_239_2_valid⟩,⟨leaf_adv350Common_239_3_valid,⟨leaf_adv350Common_239_4_valid,leaf_adv350Common_239_5_valid⟩⟩⟩,leaf_adv350Common_239_6_valid⟩

theorem middlePrimal_replay_adv350Common_239 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_239.orders model_adv350Common_239.signs := by
    simpa only [model_adv350Common_239,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_239.orders model_adv350Common_239.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_239.orders model_adv350Common_239.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_239.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_238_0_valid
    · exact cap_adv350Common_239_1_valid
    · exact cap_adv350Common_238_1_valid
    · exact cap_adv350Common_238_6_valid
    · exact cap_adv350Common_238_4_valid
    · exact cap_adv350Common_238_3_valid
    · exact cap_adv350Common_238_5_valid
    · exact cap_adv350Common_238_7_valid
  have hExtra : model_adv350Common_239.extra.eval (chartPoint p X)≤model_adv350Common_239.extra.bound := by
    simp only [model_adv350Common_239,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_239.signs i (model_adv350Common_239.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_239 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_239,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_239 valid_adv350Common_239
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (7/2 : ℝ)≤p) (hb : p≤(15/4 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,false,false]],![![true,true,true],![true,true,false],![false,false,false]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350Common_238 p ha hb X h
  · exact middlePrimal_replay_adv350Common_239 p ha hb X h

#print axioms solution
