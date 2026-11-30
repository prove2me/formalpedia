-- Prove2me | solution 1 for Hlawka350.advB4Span17p3
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:25:31.41576+00:00
-- url     : https://prove2.me/submissions/a921e247-64c4-4cda-a5c2-8645e373c60f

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
private def cap_adv350B4Span17_3_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000013637/10000000000000:ℚ),(4047423/100000000:ℚ),(10301687/50000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_3_0_valid : cap_adv350B4Span17_3_0.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_3_0) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_3_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(1486373/4000000:ℚ),(3963299/20000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_3_1_valid : cap_adv350B4Span17_3_1.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_3_1) (p:=(37/10:ℚ)) (caps:=![⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_3_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000002523/5000000000000:ℚ),(4047423/100000000:ℚ),(4047423/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_3_2_valid : cap_adv350B4Span17_3_2.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_3_2) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_3_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(1486373/4000000:ℚ),(3841571/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_3_3_valid : cap_adv350B4Span17_3_3.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_3_3) (p:=(37/10:ℚ)) (caps:=![⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_3_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(3841571/100000000:ℚ),(1486373/4000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_3_4_valid : cap_adv350B4Span17_3_4.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_3_4) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_3_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1363061561117/2000000000000:ℚ),(35791419/100000000:ℚ),(35791419/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_3_5_valid : cap_adv350B4Span17_3_5.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_3_5) (p:=(37/10:ℚ)) (caps:=![⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B4Span17_3 : ChartReplay 64 45 6 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,false,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 4388226158519939605577245427974877839892759341340664904329683895092138690637333657001670132638242190705114541116797184904979147951503124531989299062922989546371774256435697882356628202467010316038885314813897219903566231455201777111917748627896527843459527377087508739376007367149560561477428946986029579284181453933989505016156948177074347521443414137476511447947463185691393240731697235260229853814951790549218395170582523501261768773693152026856536648644131075080224487760113187482696050278832016922886058918318760201669148983468030559272912865296012747790124481232116734487339719972793266399713773840952338476225409383607834911539919882148332406388767572707354184913298584079901956916654052059839525092383426916248929772494434684455701551600745749678962862454590468065848084137715474808820107567061058301851803218031658005146391547787688674263969384428586680541401396675193714458878270811736820517054979246026386702104142987648627347327297950242709485216419703639456236207933720660827265416213831836319964592593584089943102231935713523535633424584752886680749358758652319868129390116679361945121425362978242691682005291776876926652425017211786131592704762482650 j.val
  caps := ![cap_adv350B4Span17_3_0,cap_adv350B4Span17_3_1,cap_adv350B4Span17_3_2,cap_adv350B4Span17_3_3,cap_adv350B4Span17_3_4,cap_adv350B4Span17_3_5]
  extra := asRow 0 0

private def leaf_adv350B4Span17_3_0 : ReplayLeaf 45 6 := (decodeReplayLeaf 16 1161397116821751330461613584890102114902711756166673502161841042305709691239100060339092742161835934210356477431811235404625047327397319577006720602995755122567785025612620471775330784748335844751393052603730544683814433560941520375306093318013184 (-2530631214158524229289/500000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_3_1 : ReplayLeaf 45 6 := (decodeReplayLeaf 16 1733336782094450189236134611431324959098799625683162162155286659890035640412856541230591428739876820279845626227585594195156404817429774062435235576087999776290966959568829002079070136106831408108998617717315958570266117431736769365401786853134592 (-2539611365211461355963/500000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_3_2 : ReplayLeaf 45 6 := (decodeReplayLeaf 16 1137354991704581217285607082393528269965395357999538500419718150942602176544058592206471075502937363381433823898085002298215993673604210929127320035593479303575412794721172466559415220236945953843433935863544794149149549475127967487744371022483586 (-316190415730452739107/62500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_3_3 : ReplayLeaf 45 6 := (decodeReplayLeaf 16 1182853771436435197875087044118330410449916382264265384130005579472917543256142590497406388023412077279067868625525508159163496561647862799874745456545947050127665146847038739677054513995523700893497536804883130140062615200117009031914969968468097 (-98334812781664096311/20000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_3_4 : ReplayLeaf 45 6 := (decodeReplayLeaf 16 856733557816686120684348768635331461875571964741528744124703340452500948992821244981084333489831561556454685244507497181125020986281044291046771097708414893154347164916271794528030946904690257770153768147652200241675159262953823278619206048375042 (-250486046373330066003/50000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_3_5 : ReplayLeaf 45 6 := (decodeReplayLeaf 16 750333119435408954920318227652428845516866954934819275387220769783610215852453656524394033973136716132336068321007296698605586403417561345846937978274649960351495000558392281685475976325935292068525224744505782618021128877433592579271839690653825 (-2458879385522547483/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_3_6 : ReplayLeaf 45 6 := (decodeReplayLeaf 16 631075212458587804540770057388685567915065770202503842674766783280560762664868619192836846218722604493615607074163436520073258339962642873053525218136545517373651708342339627078956169300533529663016558346549542934410225988043504222127587933393155 (-2537091142332644527977/500000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_3_7 : ReplayLeaf 45 6 := (decodeReplayLeaf 16 1013664912837474078799749343870464256607550165361284853711166797121700086961837868967140286150265890141075024260207760549823020655494892335532293253535341333800604582859982486834667551995704232051173177879024274041251032008539363282865497773523205 (-1269053498866611594309/250000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_3_8 : ReplayLeaf 45 6 := (decodeReplayLeaf 16 530279865334498731400658684323170963968576046856803510124990226560857849473493932505472845116548020168306828830868560630553543143837468322761050694071878721492170430204418916026942742156956520445862078476434743750646276945335994201651792202547459 (-1270454148783528949971/250000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_3_9 : ReplayLeaf 45 6 := (decodeReplayLeaf 16 612313920349876378922934556910210797793916791538535588911957670224130892986677161816115678451371510148436392154569702645493102929995334026141164110203818371344484010450571071197988767098693560430291198433473954189164132300838564611021152865112325 (-628661010535596244227/125000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_3_10 : ReplayLeaf 45 6 := (decodeReplayLeaf 16 1133541851185435211031098660872707929579911404911822421319825494121548430640407190645262637185671404656517219072133680500030787809267894755862378269427666199246051165649933916330059800649451699302940445962987397076831806429259482586492019960082693 (-124968700487690179119/25000000000000000000:ℚ) true)

private def tree_adv350B4Span17_3 : ChartTree 45 6 :=
  .split 0 false
    (.split 2 false
      (.split 1 false
        (.leaf leaf_adv350B4Span17_3_0)
        (.leaf leaf_adv350B4Span17_3_1))
      (.split 2 true
        (.split 0 true
          (.leaf leaf_adv350B4Span17_3_2)
          (.leaf leaf_adv350B4Span17_3_3))
        (.split 0 true
          (.leaf leaf_adv350B4Span17_3_4)
          (.leaf leaf_adv350B4Span17_3_5))))
    (.split 2 false
      (.split 0 true
        (.leaf leaf_adv350B4Span17_3_6)
        (.leaf leaf_adv350B4Span17_3_7))
      (.split 0 true
        (.leaf leaf_adv350B4Span17_3_8)
        (.split 2 true
          (.leaf leaf_adv350B4Span17_3_9)
          (.leaf leaf_adv350B4Span17_3_10))))

private theorem support_adv350B4Span17_3 : ∀ j, ((model_adv350B4Span17_3.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_3_0_valid : leaf_adv350B4Span17_3_0.Valid model_adv350B4Span17_3 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false) leaf_adv350B4Span17_3_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_3_1_valid : leaf_adv350B4Span17_3_1.Valid model_adv350B4Span17_3 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_adv350B4Span17_3_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_3_2_valid : leaf_adv350B4Span17_3_2.Valid model_adv350B4Span17_3 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 0 true false) leaf_adv350B4Span17_3_2 (by decide +kernel)
private theorem leaf_adv350B4Span17_3_3_valid : leaf_adv350B4Span17_3_3.Valid model_adv350B4Span17_3 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 0 true true) leaf_adv350B4Span17_3_3 (by decide +kernel)
private theorem leaf_adv350B4Span17_3_4_valid : leaf_adv350B4Span17_3_4.Valid model_adv350B4Span17_3 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true true).bisect 0 true false) leaf_adv350B4Span17_3_4 (by decide +kernel)
private theorem leaf_adv350B4Span17_3_5_valid : leaf_adv350B4Span17_3_5.Valid model_adv350B4Span17_3 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true true).bisect 0 true true) leaf_adv350B4Span17_3_5 (by decide +kernel)
private theorem leaf_adv350B4Span17_3_6_valid : leaf_adv350B4Span17_3_6.Valid model_adv350B4Span17_3 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false) leaf_adv350B4Span17_3_6 (by decide +kernel)
private theorem leaf_adv350B4Span17_3_7_valid : leaf_adv350B4Span17_3_7.Valid model_adv350B4Span17_3 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true) leaf_adv350B4Span17_3_7 (by decide +kernel)
private theorem leaf_adv350B4Span17_3_8_valid : leaf_adv350B4Span17_3_8.Valid model_adv350B4Span17_3 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false) leaf_adv350B4Span17_3_8 (by decide +kernel)
private theorem leaf_adv350B4Span17_3_9_valid : leaf_adv350B4Span17_3_9.Valid model_adv350B4Span17_3 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false) leaf_adv350B4Span17_3_9 (by decide +kernel)
private theorem leaf_adv350B4Span17_3_10_valid : leaf_adv350B4Span17_3_10.Valid model_adv350B4Span17_3 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true) leaf_adv350B4Span17_3_10 (by decide +kernel)

private theorem valid_adv350B4Span17_3 : tree_adv350B4Span17_3.Valid model_adv350B4Span17_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350B4Span17_3_0_valid,leaf_adv350B4Span17_3_1_valid⟩,⟨⟨leaf_adv350B4Span17_3_2_valid,leaf_adv350B4Span17_3_3_valid⟩,⟨leaf_adv350B4Span17_3_4_valid,leaf_adv350B4Span17_3_5_valid⟩⟩⟩,⟨⟨leaf_adv350B4Span17_3_6_valid,leaf_adv350B4Span17_3_7_valid⟩,⟨leaf_adv350B4Span17_3_8_valid,⟨leaf_adv350B4Span17_3_9_valid,leaf_adv350B4Span17_3_10_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B4Span17_3 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,false,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_3.orders model_adv350B4Span17_3.signs := by
    simpa only [model_adv350B4Span17_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_3.orders model_adv350B4Span17_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_3.orders model_adv350B4Span17_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_3.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_3_0_valid
    · exact cap_adv350B4Span17_3_1_valid
    · exact cap_adv350B4Span17_3_2_valid
    · exact cap_adv350B4Span17_3_3_valid
    · exact cap_adv350B4Span17_3_4_valid
    · exact cap_adv350B4Span17_3_5_valid
  have hExtra : model_adv350B4Span17_3.extra.eval (chartPoint p X)≤model_adv350B4Span17_3.extra.bound := by
    simp only [model_adv350B4Span17_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_3.signs i (model_adv350B4Span17_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_3 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_3 valid_adv350B4Span17_3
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
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,2,0]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,true,true]]]
    OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B4Span17_3 p ha hb X h

#print axioms solution
