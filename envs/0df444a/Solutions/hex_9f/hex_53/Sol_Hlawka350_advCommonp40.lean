-- Prove2me | solution 1 for Hlawka350.advCommonp40
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:34:23.116834+00:00
-- url     : https://prove2.me/submissions/de57749e-4ca7-4c12-b159-a7964fae39c7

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
private def cap_adv350Common_196_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_196_0_valid : cap_adv350Common_196_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_196_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_196_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_196_1_valid : cap_adv350Common_196_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_196_1) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_196_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_196_2_valid : cap_adv350Common_196_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_196_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_196_3 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3653087954713/5000000000000:ℚ),(26085389/100000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_196_3_valid : cap_adv350Common_196_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_196_3) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_196_4 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(728401203433/1250000000000:ℚ),(48539511/100000000:ℚ),(33210593/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_196_4_valid : cap_adv350Common_196_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_196_4) (p:=(7/2:ℚ)) (caps:=![⟨(456693084027/1250000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_196_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(10483721/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_196_5_valid : cap_adv350Common_196_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_196_5) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_196_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_196_6_valid : cap_adv350Common_196_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_196_6) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_196_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_196_7_valid : cap_adv350Common_196_7.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_196_7) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_196_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_196_8_valid : cap_adv350Common_196_8.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_196_8) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_196 : ChartReplay 64 89 9 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 451237863206997223858750618424629978271443931171017785441230004155139038134335429482980419904430056642820814589145722832620959457796407692257821792400568814646273549198462096197107007650097436625228711755168669291371291576570353012443718358326743663501980059361590490499384803689683119427535867357466875188378290518366341643187261999211007656304868530277862737051703165691278680338394934210388542622771331185861937964918644083623765329978052885061559561475207070078833550555505122526691370216438280171726828322891232392583351537202432302221534918922451143668973557456147624507127774592102784555166104026369650097467997952716866984937723828932492397475019577118737598447745020650103774567615415619389175319839399046213638078172878722409863613352322857773801760500941608246929845556215903759148632214441092102885404430752011722957587601374458886493024450235407033673224365728996004701881954944568270908156940063495805404206774395950989094554010398232313230651149074975659862214365274649873918489537489307772542978383482707801756567112889633700024093551635701206753556146098840137885595751809315109676237820830022872433159593053798882570523941338467762187080139541696362872036106531173242121688991886463906571573042370821729850901607270773023065400172865490841051098897600599842214982317534776020492136193188659653558641055458652834660858421002994046290850003655952123561610729760591883523934165961548946531983828787198115845365428900515741350590068201782068783325081457028537064689418597809127664444644989838271107063573061154345106416226975280052502089706259331952061738681657867033882687152796969135243665325407524652055769368132051141221148089271077589295049667020275962196113032163324404558394244128038253098695408667310790250672795732619893028598564671644900868497076601758016896744463743194612806354721221147991408446605239354556230195148465167092855805034697202119272480569680015178888705935433015506464992742117916567286348779691284045675684310890928125614035539298598748751026389824090258038476234567989947045488364757794711465859890299767827736432014563610281795718379275152993508608192604479232789775986626648190800763089128925150292167367851428049897604112337873773481197285956485460491442242559241696351726790073911529530971534368457702369340067438530406105879988056563379876518742617290067879 j.val
  caps := ![cap_adv350Common_196_0,cap_adv350Common_196_1,cap_adv350Common_196_2,cap_adv350Common_196_3,cap_adv350Common_196_4,cap_adv350Common_196_5,cap_adv350Common_196_6,cap_adv350Common_196_7,cap_adv350Common_196_8]
  extra := asRow 0 0

private def leaf_adv350Common_196_0 : ReplayLeaf 89 9 := (decodeReplayLeaf 11 2839542967959196840183312071762335930294448057366052132461085204943521461173210903898901327716761159919905587895136498328474021470127865151525967132901643645026554708224 (-2253051339521836814523/500000000000000000000:ℚ) true)
private def leaf_adv350Common_196_1 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 364336740901536541019701854262238235273537168136285412803361654551556144833670363266086882902567388427394180761621157893469893215400583607321608032399396041829779348524687930039313330273734297164068701181911527188109378972768938392957607105331457 (-2297518442189485513197/500000000000000000000:ℚ) true)
private def leaf_adv350Common_196_2 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 3457756057902804875432266175026465246829926224203083222985691139817742900015622812184197851965725462345583513889419577396376488055124554339506658982339140509694238034880783296180636032565602761437614569588480673603964089993591377007119860954661120 (-2281583304674951529/500000000000000000:ℚ) true)
private def leaf_adv350Common_196_3 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 2061914497642823231000281356880162495375965740773789821210897491549093382211866552738840748364043421334653084977475590585973596234637504221115598701018322648715552599764730337353695194723003249700749674885866750146189086684491798073164389234970755 (-2281163079121852560177/500000000000000000000:ℚ) true)
private def leaf_adv350Common_196_4 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 1486513221236861252071933920307988687575449748123444435474671047014089218293628022862366161780646855439326285253651403960745430607646348200902745706308282211190226554568137952553735918764137458467571611885518439727383331486752770018241176609288321 (-2246077627449478935207/500000000000000000000:ℚ) true)
private def leaf_adv350Common_196_5 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 3171629032035585915051033306120982606988812121042815094544182378634775297479180432074390177758233513716649611896541924115624031172447740957995086884019971901517826645888248500738095757884401212415611183083681243432735004317635084851225418456051841 (-1128191124950629243323/250000000000000000000:ℚ) true)
private def leaf_adv350Common_196_6 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 2661784000916375026439684132352080141849094769417995455389564098149520067552039400733192758052262740897106989596540103031658384396461864068023696491371906003807177298747002416228626775493089377661251611322529508138997422936884348409330983426572417 (-57151501188451443789/12500000000000000000:ℚ) true)
private def leaf_adv350Common_196_7 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 2322169861932850070981354937625564264898159530859517123176576914896038138581784406808185482484386419535538284160405584408515833988953582619695208040338704384697356760325757511038231541777374601193905256674689423143985881990708878462970980229624068 (-573410547683565324963/125000000000000000000:ℚ) true)
private def leaf_adv350Common_196_8 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 1647857056667813787778180606197962937086608595884637272642653366490108997942186384423144404987717243650572479491737486345436165292175013682353921093272435822105715662520051552132219297930316026021082067103723097833877990942301994389516605268279425 (-2273847812031130109043/500000000000000000000:ℚ) true)
private def leaf_adv350Common_196_9 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 407965845852114428966448949071493919791182570471512012315388685880191049996723719972368762420005901425694648809251580047188694385699702107806221090582734167164016289363828005059774515451660885542108084098313956567248016224902269924577154261115009 (-1146638739042760534791/250000000000000000000:ℚ) true)
private def leaf_adv350Common_196_10 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 916840081791920500564717841278414891415941845153303933023744264713597277804077239897085921195161600519951401325976053115870332034807812196349973688393529160308567872137451909584249148415683427236855336783267488241609157302421078537811760919634179 (-1155351169723844739963/250000000000000000000:ℚ) true)
private def leaf_adv350Common_196_11 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 377356039081734526519888823485031392906874915506485191503340707907132405072222797124787671394933775021848300048888757507482132517771053668495811775771156717069911606691368172019410065278526896331093104134467256120831569238712686065694514461520132 (-288683208664468117701/62500000000000000000:ℚ) true)
private def leaf_adv350Common_196_12 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 2308736078933627264799658665641684954257695349213472627669818648001189611266147003409723349364446516982310669389421375221439575735207222819206723971004620852646973689747979637375799689395625502039053587716612321402713128698013448430991055435268358 (-573506206193565247527/125000000000000000000:ℚ) true)
private def leaf_adv350Common_196_13 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 905605180739664737092875114388886795227197048301211471334139004638335415391944452482783675943864588761399767802309350293195881990179000691114654714061005987193049678141134647522902111651101849942594838483200118861222531716175019555680519824879878 (-578421157115536667529/125000000000000000000:ℚ) true)
private def leaf_adv350Common_196_14 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 1631180118148798868977997318549240927275961123078166498789910353046380682847319617686727531664730176917447426538126943027092235697734268446125634136343616461354012658146071304353149764414513060725423096280687681875244978762914598509002243534598408 (-2318272625601019019241/500000000000000000000:ℚ) true)
private def leaf_adv350Common_196_15 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 3323630015509612610701080646825820103448156546674479014761076422528131502850637011841737892240729905483877402026818097244212334561475552897637925890307519534491208348351037901029332490531375878037976011963579072667959531324252021356974372067311872 (-2310224661140627247/500000000000000000:ℚ) true)
private def leaf_adv350Common_196_16 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 2405898999148474275679102849823682997428260860299012118595884578638917702362246886836207316959929490311323193344148858362229616146526559570459751523057354591034550232821129753580983454480719752138070102150397135667204063644718957223321236227064064 (-2254858692006247950999/500000000000000000000:ℚ) true)
private def leaf_adv350Common_196_17 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 664095845056562842647331047428217370550415162142417050096028204116976738305369575450437755169842114173839035916030310166388363963059433515547799070533184139792506056215450355633108910578711271688305373252826294554102420657036181431199325309993216 (-35688207171846174321/7812500000000000000:ℚ) true)
private def leaf_adv350Common_196_18 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 1780116263395250236583620923486444529345299978308432687579117768309065635902106033712513991619204343908830597740664322669981127387977665781863574350893991796906577444448053977723151779732275818974894471685760730413612073557824954254709490447384833 (-1158469128793903606173/250000000000000000000:ℚ) true)
private def leaf_adv350Common_196_19 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 170739328954773839203591168247157735976002268048435261067534395911549494065364130264612449684174462302074699169997894830110512112596117275358633658346305419501988838628379714854608130268269711355512813131123599713312464113936172934763332639342722 (-2316095953488986884647/500000000000000000000:ℚ) true)
private def leaf_adv350Common_196_20 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 95879692812136763084320698562424550059521216126401784249431356695371043807392237510660860784277030159022064054473461988044124174407769471316892618196860593692366728888709535876607387893490153810897932126632732869236185954983366031732425361834246 (-570774187374335677353/125000000000000000000:ℚ) true)
private def leaf_adv350Common_196_21 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 709597270123028490637645575727524988379726039079988499720447672214733693006081259707816853000179858120925617049635663759497814523170569360878938185404084889139237057360472201841875466127035320289340086830721959387240158328896030952670220681345 (-2319412063256945848659/500000000000000000000:ℚ) true)

private def tree_adv350Common_196 : ChartTree 89 9 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv350Common_196_0)
          (.leaf leaf_adv350Common_196_1))
        (.split 0 false
          (.leaf leaf_adv350Common_196_2)
          (.leaf leaf_adv350Common_196_3)))
      (.split 0 false
        (.split 1 false
          (.leaf leaf_adv350Common_196_4)
          (.leaf leaf_adv350Common_196_5))
        (.split 1 false
          (.split 2 false
            (.split 2 true
              (.split 0 false
                (.leaf leaf_adv350Common_196_6)
                (.leaf leaf_adv350Common_196_7))
              (.leaf leaf_adv350Common_196_8))
            (.leaf leaf_adv350Common_196_9))
          (.split 2 true
            (.split 2 false
              (.split 0 false
                (.leaf leaf_adv350Common_196_10)
                (.leaf leaf_adv350Common_196_11))
              (.leaf leaf_adv350Common_196_12))
            (.leaf leaf_adv350Common_196_13)))))
    (.split 0 true
      (.split 1 false
        (.leaf leaf_adv350Common_196_14)
        (.split 0 false
          (.split 2 false
            (.split 2 true
              (.leaf leaf_adv350Common_196_15)
              (.leaf leaf_adv350Common_196_16))
            (.leaf leaf_adv350Common_196_17))
          (.leaf leaf_adv350Common_196_18)))
      (.split 0 false
        (.leaf leaf_adv350Common_196_19)
        (.split 1 false
          (.leaf leaf_adv350Common_196_20)
          (.leaf leaf_adv350Common_196_21))))

private theorem support_adv350Common_196 : ∀ j, ((model_adv350Common_196.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_196_0_valid : leaf_adv350Common_196_0.Valid model_adv350Common_196 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_196) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_adv350Common_196_0 (by decide +kernel)
private theorem leaf_adv350Common_196_1_valid : leaf_adv350Common_196_1.Valid model_adv350Common_196 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_196) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv350Common_196_1 (by decide +kernel)
private theorem leaf_adv350Common_196_2_valid : leaf_adv350Common_196_2.Valid model_adv350Common_196 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_196) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv350Common_196_2 (by decide +kernel)
private theorem leaf_adv350Common_196_3_valid : leaf_adv350Common_196_3.Valid model_adv350Common_196 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_196) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv350Common_196_3 (by decide +kernel)
private theorem leaf_adv350Common_196_4_valid : leaf_adv350Common_196_4.Valid model_adv350Common_196 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_196) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false).bisect 1 false false) leaf_adv350Common_196_4 (by decide +kernel)
private theorem leaf_adv350Common_196_5_valid : leaf_adv350Common_196_5.Valid model_adv350Common_196 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_196) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false).bisect 1 false true) leaf_adv350Common_196_5 (by decide +kernel)
private theorem leaf_adv350Common_196_6_valid : leaf_adv350Common_196_6.Valid model_adv350Common_196 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_196) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 0 false false) leaf_adv350Common_196_6 (by decide +kernel)
private theorem leaf_adv350Common_196_7_valid : leaf_adv350Common_196_7.Valid model_adv350Common_196 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_196) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 0 false true) leaf_adv350Common_196_7 (by decide +kernel)
private theorem leaf_adv350Common_196_8_valid : leaf_adv350Common_196_8.Valid model_adv350Common_196 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_196) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true true) leaf_adv350Common_196_8 (by decide +kernel)
private theorem leaf_adv350Common_196_9_valid : leaf_adv350Common_196_9.Valid model_adv350Common_196 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_196) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_adv350Common_196_9 (by decide +kernel)
private theorem leaf_adv350Common_196_10_valid : leaf_adv350Common_196_10.Valid model_adv350Common_196 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_196) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false false) leaf_adv350Common_196_10 (by decide +kernel)
private theorem leaf_adv350Common_196_11_valid : leaf_adv350Common_196_11.Valid model_adv350Common_196 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_196) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_adv350Common_196_11 (by decide +kernel)
private theorem leaf_adv350Common_196_12_valid : leaf_adv350Common_196_12.Valid model_adv350Common_196 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_196) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) leaf_adv350Common_196_12 (by decide +kernel)
private theorem leaf_adv350Common_196_13_valid : leaf_adv350Common_196_13.Valid model_adv350Common_196 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_196) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 true true) leaf_adv350Common_196_13 (by decide +kernel)
private theorem leaf_adv350Common_196_14_valid : leaf_adv350Common_196_14.Valid model_adv350Common_196 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_196) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) leaf_adv350Common_196_14 (by decide +kernel)
private theorem leaf_adv350Common_196_15_valid : leaf_adv350Common_196_15.Valid model_adv350Common_196 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_196) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 2 true false) leaf_adv350Common_196_15 (by decide +kernel)
private theorem leaf_adv350Common_196_16_valid : leaf_adv350Common_196_16.Valid model_adv350Common_196 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_196) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 2 true true) leaf_adv350Common_196_16 (by decide +kernel)
private theorem leaf_adv350Common_196_17_valid : leaf_adv350Common_196_17.Valid model_adv350Common_196 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_196) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true) leaf_adv350Common_196_17 (by decide +kernel)
private theorem leaf_adv350Common_196_18_valid : leaf_adv350Common_196_18.Valid model_adv350Common_196 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_196) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv350Common_196_18 (by decide +kernel)
private theorem leaf_adv350Common_196_19_valid : leaf_adv350Common_196_19.Valid model_adv350Common_196 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_196) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 0 false false) leaf_adv350Common_196_19 (by decide +kernel)
private theorem leaf_adv350Common_196_20_valid : leaf_adv350Common_196_20.Valid model_adv350Common_196 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_196) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 0 false true).bisect 1 false false) leaf_adv350Common_196_20 (by decide +kernel)
private theorem leaf_adv350Common_196_21_valid : leaf_adv350Common_196_21.Valid model_adv350Common_196 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_196) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 0 false true).bisect 1 false true) leaf_adv350Common_196_21 (by decide +kernel)

private theorem valid_adv350Common_196 : tree_adv350Common_196.Valid model_adv350Common_196 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_196_0_valid,leaf_adv350Common_196_1_valid⟩,⟨leaf_adv350Common_196_2_valid,leaf_adv350Common_196_3_valid⟩⟩,⟨⟨leaf_adv350Common_196_4_valid,leaf_adv350Common_196_5_valid⟩,⟨⟨⟨⟨leaf_adv350Common_196_6_valid,leaf_adv350Common_196_7_valid⟩,leaf_adv350Common_196_8_valid⟩,leaf_adv350Common_196_9_valid⟩,⟨⟨⟨leaf_adv350Common_196_10_valid,leaf_adv350Common_196_11_valid⟩,leaf_adv350Common_196_12_valid⟩,leaf_adv350Common_196_13_valid⟩⟩⟩⟩,⟨⟨leaf_adv350Common_196_14_valid,⟨⟨⟨leaf_adv350Common_196_15_valid,leaf_adv350Common_196_16_valid⟩,leaf_adv350Common_196_17_valid⟩,leaf_adv350Common_196_18_valid⟩⟩,⟨leaf_adv350Common_196_19_valid,⟨leaf_adv350Common_196_20_valid,leaf_adv350Common_196_21_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350Common_196 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_196.orders model_adv350Common_196.signs := by
    simpa only [model_adv350Common_196,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_196.orders model_adv350Common_196.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_196.orders model_adv350Common_196.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_196.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_196_0_valid
    · exact cap_adv350Common_196_1_valid
    · exact cap_adv350Common_196_2_valid
    · exact cap_adv350Common_196_3_valid
    · exact cap_adv350Common_196_4_valid
    · exact cap_adv350Common_196_5_valid
    · exact cap_adv350Common_196_6_valid
    · exact cap_adv350Common_196_7_valid
    · exact cap_adv350Common_196_8_valid
  have hExtra : model_adv350Common_196.extra.eval (chartPoint p X)≤model_adv350Common_196.extra.bound := by
    simp only [model_adv350Common_196,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_196.signs i (model_adv350Common_196.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_196 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_196,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_196 valid_adv350Common_196
private def cap_adv350Common_197_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_197_2_valid : cap_adv350Common_197_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_197_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_197_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3653087954713/5000000000000:ℚ),(746249/2000000:ℚ),(26085389/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_197_5_valid : cap_adv350Common_197_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_197_5) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(456693084027/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(456693084027/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_197_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(728401203433/1250000000000:ℚ),(33210593/100000000:ℚ),(48539511/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_197_6_valid : cap_adv350Common_197_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_197_6) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(456693084027/1250000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(456693084027/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_197 : ChartReplay 64 85 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 14543292640410071198707318491723355799291206944950399152641646904921504596112729877677516830041833534740768602138539343442482126734705782736332070101280968553546328272265118822412798214384830518374946657438043666402230912907207899793721226334797692435722898427780993997860418624545372753567316563767240180729273687791410477539203363988174550245842079663655443177000121305779679350440986031134684348039497435833134011722950010466952885810095017385354153156273648218952859580652502255346050866112284947371273789405016005100714995999041002348122845581055092280633193519294895289887142478615315588872612604903682903407040241120110256107715727964237419511444030529829763397477696527573142777153181250840396917028064143371476958830686933153521901505660070796490901809026078228942647844629680528949288279742996471112818549926232229103272019005064891342305834683432696498293052967054570813294342542470189175808087317524309947473956447612797940913150867023455304678297348250590145395422992806496562996899199256987199228432173518958530394725508451654375712485013453831480044332040683985463129199539934325895926388901024060135722729485823062973554030087737296267640568402777850734599902942104602780241966491601193972208670385721455250834387447673654960456183053110739785334252496381137933972830399346914085082775784403113895947594377357879506475346169875696337667940846232707373754470614318947303339734267328102683632842291682309705336965163333443090068996411781178980609812785958896769284815510911040120847663137125628288317185217498938097387030216388294368497771895429591842919358725309108672783538758631064723229044046941549494719276395205809166984069655565701307795585569143883803468512896983143654168808881301366261222159240970416179922262144199383196806621355650824483818367229211347822702975868136147250847494002633985022138754483316759729568335249309186264823375375159758204262017703291102674892079039604416771488725424028926908130514848455437223173845490348852266907731851650650217462084321844618661485539670410705246724566077353037834689801707529314981303934146753559923094962858974941500137011809632988951406385903832064358996039131875492404937017540632171715059498457236567055466624446660216660963502 j.val
  caps := ![cap_adv350Common_196_0,cap_adv350Common_196_2,cap_adv350Common_197_2,cap_adv350Common_196_1,cap_adv350Common_196_6,cap_adv350Common_197_5,cap_adv350Common_197_6,cap_adv350Common_196_7]
  extra := asRow 0 0

private def leaf_adv350Common_197_0 : ReplayLeaf 85 8 := (decodeReplayLeaf 13 34623772729856851141579559490112389130227556927921423842464510869640841616034762614287428119191820673980363375344162157323879819605729696886507214770126956015779951509905586790486391431802164868120832 (-562625737140859539849/125000000000000000000:ℚ) true)
private def leaf_adv350Common_197_1 : ReplayLeaf 85 8 := (decodeReplayLeaf 16 891140720665797451365617334138597220949774558076041602090491372160038394380746421460359679896813759474255584449317484979389525210908961270410764920497711460457418979897226289863935977445059363717068565685696626485043410927063832339244507660267649 (-556835943368407853799/125000000000000000000:ℚ) true)
private def leaf_adv350Common_197_2 : ReplayLeaf 85 8 := (decodeReplayLeaf 16 463493006727843153815343268553717865238190272063666260194909436370166534051474313817268780731676453415176211457214471744489778801458852799652740757144278952917994087680819575502923219238460627083913341131296120335309270017038882241000622427046146 (-2299368831738743947977/500000000000000000000:ℚ) true)
private def leaf_adv350Common_197_3 : ReplayLeaf 85 8 := (decodeReplayLeaf 16 300160904837049346914589116087511214786327348099160275961963673817281758366493491657699691918241524798115435864902188490849533915737153678584600189995506371665401061700347572213354021725397152299485060776857786064721553232648769567790140103913731 (-1145847118086672677781/250000000000000000000:ℚ) true)
private def leaf_adv350Common_197_4 : ReplayLeaf 85 8 := (decodeReplayLeaf 16 112892011619580141631482082405837886815999714576279358134971101554070786392599502971675195532889221795690975489974918698050976798144204710175689663310862435373325881904251288379650633754816180908191338079501200335833817378047895197049521660068099 (-558502212115225515681/125000000000000000000:ℚ) true)
private def leaf_adv350Common_197_5 : ReplayLeaf 85 8 := (decodeReplayLeaf 16 2479270287585215582000243392326324563544782267710190014062137409230045819855670440927687186113261113034913518686232201336567599804962494518527734665655030903766813337377765929599008505868939960975607664939135023901280523743859932405089795245703428 (-2317030013180035593321/500000000000000000000:ℚ) true)
private def leaf_adv350Common_197_6 : ReplayLeaf 85 8 := (decodeReplayLeaf 16 463575992251214528212234089680325596370622727147591259151604354115917665419019369079209461234073722044104349291246079496961102236429078002109400753388628741571335011918278236317649518347689981386235041477900049846684994997799638397654987028271364 (-570928328016833335047/125000000000000000000:ℚ) true)
private def leaf_adv350Common_197_7 : ReplayLeaf 85 8 := (decodeReplayLeaf 16 3478786845189450583822981568880897453222121153891697225718655891829244780510879542107138926972174887574606565716870787577195760532953998052459267692301790759910330274904242189601933757258382071178625704879763384587541839550748062994918612424294656 (-2283262325630913711/500000000000000000:ℚ) true)
private def leaf_adv350Common_197_8 : ReplayLeaf 85 8 := (decodeReplayLeaf 16 1150274816653844719494637309559635101429645627458373240231489485040783636494185443630192386566511339351688031362602321900684672607773325163658289358905539394373616528431102823531471849105799712661698003294824363700231697258795501972164237707939971 (-2306693087047566070137/500000000000000000000:ℚ) true)
private def leaf_adv350Common_197_9 : ReplayLeaf 85 8 := (decodeReplayLeaf 16 3329954705339993534210941916880290095001370263691183854227164694788402783367181462275888864739119546568167470065002745564961571066306622783538348512556786518658365714769086536737683529702000489775009784674419325182732461656419875392447841660141824 (-576831654333087663/125000000000000000:ℚ) true)
private def leaf_adv350Common_197_10 : ReplayLeaf 85 8 := (decodeReplayLeaf 16 1753092285573876628003743788908705200494770850073535972113740605952503364344598613931614278161702979707522709111066984447629224765485342769756871336839057461641525565287259072786604227095976206783461401296843852539898949589716912572665257440411907 (-115614841437006585861/25000000000000000000:ℚ) true)
private def leaf_adv350Common_197_11 : ReplayLeaf 85 8 := (decodeReplayLeaf 16 1964911635821297865202793672380584300394101298165040989252120745152467401282279640212043366586811095559389495742770050650566889126402645663931920155116407557841249541807073691817897435310935234396017341780870040496743789996586632688520356000530561 (-566890078045681155801/125000000000000000000:ℚ) true)
private def leaf_adv350Common_197_12 : ReplayLeaf 85 8 := (decodeReplayLeaf 16 980457706070036334195493073096081747479886526212466552200867897123127831331410879486652389566897628409984069900811890357899363872024213690694794571344423405720519914521691888763020851082528244345310762032451688101018854051606902303155341124571265 (-458185501883051847009/100000000000000000000:ℚ) true)
private def leaf_adv350Common_197_13 : ReplayLeaf 85 8 := (decodeReplayLeaf 16 651472538374110421458941411811993977843700029641732614013713288140303723060150527723126732974866657391324962164611139474087283810149118387936537357372182310034132960636311604867747217045342714576930276493923991841367150327812953440910432454533381 (-1157929412059593725379/250000000000000000000:ℚ) true)
private def leaf_adv350Common_197_14 : ReplayLeaf 85 8 := (decodeReplayLeaf 16 739700397389691333321648607507314973660905652995297655271499318738144986630346678934293452065413285157980285545786000593424001882670646481143176713998446224668792811262150807615418396007913870433056160963226773627961757224711279427652768048550150 (-1154871870787701255759/250000000000000000000:ℚ) true)
private def leaf_adv350Common_197_15 : ReplayLeaf 85 8 := (decodeReplayLeaf 16 2239989318975400763833801911946631525370320300757372596925678970606569643824779716367829965446593514235590765515405044256732293569324556252801778347694082838481853298009676265626647280653521915601354179868652442061555354065760915792457687801168001 (-35436609679078036221/7812500000000000000:ℚ) true)
private def leaf_adv350Common_197_16 : ReplayLeaf 85 8 := (decodeReplayLeaf 16 318778391837621505292837150822149611184270146839014897135912242488079248653461866728501071805536622133472620601864311042800875737756456608757745180499202753232231282077765351492844055283986251341941914093785549154872438707032500524803819051098241 (-44022648550375389/10000000000000000:ℚ) true)
private def leaf_adv350Common_197_17 : ReplayLeaf 85 8 := (decodeReplayLeaf 11 458399026070377382932091316155735879267969351341689898539115916177849009616617225331369079803377052702932992366758452467046101292538490338783873921118308644030214406404 (-1159292191788212126889/250000000000000000000:ℚ) true)

private def tree_adv350Common_197 : ChartTree 85 8 :=
  .split 1 false
    (.split 0 false
      (.split 1 true
        (.split 0 true
          (.leaf leaf_adv350Common_197_0)
          (.leaf leaf_adv350Common_197_1))
        (.leaf leaf_adv350Common_197_2))
      (.split 0 true
        (.split 1 true
          (.leaf leaf_adv350Common_197_3)
          (.leaf leaf_adv350Common_197_4))
        (.split 1 true
          (.leaf leaf_adv350Common_197_5)
          (.leaf leaf_adv350Common_197_6))))
    (.split 0 true
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv350Common_197_7)
          (.leaf leaf_adv350Common_197_8))
        (.split 0 false
          (.leaf leaf_adv350Common_197_9)
          (.leaf leaf_adv350Common_197_10)))
      (.split 0 false
        (.split 1 true
          (.leaf leaf_adv350Common_197_11)
          (.leaf leaf_adv350Common_197_12))
        (.split 1 true
          (.split 2 true
            (.split 2 false
              (.split 0 true
                (.leaf leaf_adv350Common_197_13)
                (.leaf leaf_adv350Common_197_14))
              (.leaf leaf_adv350Common_197_15))
            (.leaf leaf_adv350Common_197_16))
          (.leaf leaf_adv350Common_197_17))))

private theorem support_adv350Common_197 : ∀ j, ((model_adv350Common_197.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_197_0_valid : leaf_adv350Common_197_0.Valid model_adv350Common_197 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_197) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false) leaf_adv350Common_197_0 (by decide +kernel)
private theorem leaf_adv350Common_197_1_valid : leaf_adv350Common_197_1.Valid model_adv350Common_197 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_197) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) leaf_adv350Common_197_1 (by decide +kernel)
private theorem leaf_adv350Common_197_2_valid : leaf_adv350Common_197_2.Valid model_adv350Common_197 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_197) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_adv350Common_197_2 (by decide +kernel)
private theorem leaf_adv350Common_197_3_valid : leaf_adv350Common_197_3.Valid model_adv350Common_197 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_197) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true false) leaf_adv350Common_197_3 (by decide +kernel)
private theorem leaf_adv350Common_197_4_valid : leaf_adv350Common_197_4.Valid model_adv350Common_197 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_197) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true true) leaf_adv350Common_197_4 (by decide +kernel)
private theorem leaf_adv350Common_197_5_valid : leaf_adv350Common_197_5.Valid model_adv350Common_197 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_197) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true false) leaf_adv350Common_197_5 (by decide +kernel)
private theorem leaf_adv350Common_197_6_valid : leaf_adv350Common_197_6.Valid model_adv350Common_197 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_197) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true true) leaf_adv350Common_197_6 (by decide +kernel)
private theorem leaf_adv350Common_197_7_valid : leaf_adv350Common_197_7.Valid model_adv350Common_197 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_197) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 0 false false) leaf_adv350Common_197_7 (by decide +kernel)
private theorem leaf_adv350Common_197_8_valid : leaf_adv350Common_197_8.Valid model_adv350Common_197 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_197) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_adv350Common_197_8 (by decide +kernel)
private theorem leaf_adv350Common_197_9_valid : leaf_adv350Common_197_9.Valid model_adv350Common_197 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_197) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 0 false false) leaf_adv350Common_197_9 (by decide +kernel)
private theorem leaf_adv350Common_197_10_valid : leaf_adv350Common_197_10.Valid model_adv350Common_197 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_197) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 0 false true) leaf_adv350Common_197_10 (by decide +kernel)
private theorem leaf_adv350Common_197_11_valid : leaf_adv350Common_197_11.Valid model_adv350Common_197 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_197) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false false).bisect 1 true false) leaf_adv350Common_197_11 (by decide +kernel)
private theorem leaf_adv350Common_197_12_valid : leaf_adv350Common_197_12.Valid model_adv350Common_197 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_197) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false false).bisect 1 true true) leaf_adv350Common_197_12 (by decide +kernel)
private theorem leaf_adv350Common_197_13_valid : leaf_adv350Common_197_13.Valid model_adv350Common_197 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_197) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 true false) leaf_adv350Common_197_13 (by decide +kernel)
private theorem leaf_adv350Common_197_14_valid : leaf_adv350Common_197_14.Valid model_adv350Common_197 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_197) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 true true) leaf_adv350Common_197_14 (by decide +kernel)
private theorem leaf_adv350Common_197_15_valid : leaf_adv350Common_197_15.Valid model_adv350Common_197 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_197) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 2 false true) leaf_adv350Common_197_15 (by decide +kernel)
private theorem leaf_adv350Common_197_16_valid : leaf_adv350Common_197_16.Valid model_adv350Common_197 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_197) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_adv350Common_197_16 (by decide +kernel)
private theorem leaf_adv350Common_197_17_valid : leaf_adv350Common_197_17.Valid model_adv350Common_197 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_197) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true true) leaf_adv350Common_197_17 (by decide +kernel)

private theorem valid_adv350Common_197 : tree_adv350Common_197.Valid model_adv350Common_197 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_197_0_valid,leaf_adv350Common_197_1_valid⟩,leaf_adv350Common_197_2_valid⟩,⟨⟨leaf_adv350Common_197_3_valid,leaf_adv350Common_197_4_valid⟩,⟨leaf_adv350Common_197_5_valid,leaf_adv350Common_197_6_valid⟩⟩⟩,⟨⟨⟨leaf_adv350Common_197_7_valid,leaf_adv350Common_197_8_valid⟩,⟨leaf_adv350Common_197_9_valid,leaf_adv350Common_197_10_valid⟩⟩,⟨⟨leaf_adv350Common_197_11_valid,leaf_adv350Common_197_12_valid⟩,⟨⟨⟨⟨leaf_adv350Common_197_13_valid,leaf_adv350Common_197_14_valid⟩,leaf_adv350Common_197_15_valid⟩,leaf_adv350Common_197_16_valid⟩,leaf_adv350Common_197_17_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350Common_197 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_197.orders model_adv350Common_197.signs := by
    simpa only [model_adv350Common_197,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_197.orders model_adv350Common_197.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_197.orders model_adv350Common_197.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_197.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_196_0_valid
    · exact cap_adv350Common_196_2_valid
    · exact cap_adv350Common_197_2_valid
    · exact cap_adv350Common_196_1_valid
    · exact cap_adv350Common_196_6_valid
    · exact cap_adv350Common_197_5_valid
    · exact cap_adv350Common_197_6_valid
    · exact cap_adv350Common_196_7_valid
  have hExtra : model_adv350Common_197.extra.eval (chartPoint p X)≤model_adv350Common_197.extra.bound := by
    simp only [model_adv350Common_197,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_197.signs i (model_adv350Common_197.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_197 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_197,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_197 valid_adv350Common_197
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
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![false,true,true]],![![true,true,true],![true,true,true],![false,true,false]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350Common_196 p ha hb X h
  · exact middlePrimal_replay_adv350Common_197 p ha hb X h

#print axioms solution
