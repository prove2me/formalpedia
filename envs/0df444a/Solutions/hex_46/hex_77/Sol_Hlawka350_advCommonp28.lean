-- Prove2me | solution 1 for Hlawka350.advCommonp28
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:32:57.923866+00:00
-- url     : https://prove2.me/submissions/f569f6be-c664-485c-a46b-12cb737d7723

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
private def cap_adv350Common_79_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_79_0_valid : cap_adv350Common_79_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_79_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_79_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_79_1_valid : cap_adv350Common_79_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_79_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_79_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_79_2_valid : cap_adv350Common_79_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_79_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_79_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_79_3_valid : cap_adv350Common_79_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_79_3) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_79_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_79_4_valid : cap_adv350Common_79_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_79_4) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_79_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_79_5_valid : cap_adv350Common_79_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_79_5) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_79_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_79_6_valid : cap_adv350Common_79_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_79_6) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_79_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(10483721/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_79_7_valid : cap_adv350Common_79_7.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_79_7) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_79_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_79_8_valid : cap_adv350Common_79_8.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_79_8) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_79 : ChartReplay 64 69 9 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 11064919262114731970541669995303611182453899446860231005801591519401950715598391295940929120634311809622815703614751667622667466871268626865868779661079511052029454822796140450596305897476904710325403391657824297385482941170059230812373808629308521607497805583939283739129557904562569963294034416183931814124204996105287421194690507168051617426730544601325521141007538714052223014163012239826963323592731257410899711847734270118249627529786500264579681888803178993391908448175160583643674583533228787777616917773362915366181180728021312902867599198675814690210129584531118353549207734922359938914626539830401213457978135023173330593333798088524683508226016065051498238529895509502379989941627745337045571157101550972682348042195797573414669283971024254040216531584478421774232458352644510580091645705159249854166741220973589650147384438477520286975468959984422345065441576029756587796085318092581180578203308166390744357999199972304450734396256767947085303027662708374247709412038219249682408673580768895726950750015384999088169775318394740073889084661658227611243988645448003585232779551003034375505613497674312644582068038719649378032877589302423861425562037241473647722935147287412880208787363590289665601023776482942298544929662500388822108270057726032029999396365262278766959093181493766070901942405692247163625800034385976742701657754700475223031150048464422439804343857763348012770180646902130966096762542657237067458408484837562074197384295680992807052292193685165381073889013202131822312943082448746249260711763137691121152462287794188463307823035439117033537957939169359599963945120615421163970850135685623642504311513363575449697823094716656685672170391672471618060969205692075928392744127367489561664189993987163515911099191835020211757589953853985675084228824864901236737795 j.val
  caps := ![cap_adv350Common_79_0,cap_adv350Common_79_1,cap_adv350Common_79_2,cap_adv350Common_79_3,cap_adv350Common_79_4,cap_adv350Common_79_5,cap_adv350Common_79_6,cap_adv350Common_79_7,cap_adv350Common_79_8]
  extra := asRow 0 0

private def leaf_adv350Common_79_0 : ReplayLeaf 69 9 := (decodeReplayLeaf 16 2163206064856602652548001567451866131844726443788674796333567038229103980484874292943273759994048467363446064283548172791720802863910616188075399869376940495691813877931374353130223446405382113896216919502348345666347378747229014010834347590656130 (-287384379345318429/62500000000000000:ℚ) true)
private def leaf_adv350Common_79_1 : ReplayLeaf 69 9 := (decodeReplayLeaf 16 1881382617179455447231866524832594435505749284670541441682716792805028984877994826075461491064382819711981396356283531477250562152461396626878864744110754243376942475834955997408139734573231269739122345781610041369963174257827680056141588068233346 (-562907808850963413/125000000000000000:ℚ) true)
private def leaf_adv350Common_79_2 : ReplayLeaf 69 9 := (decodeReplayLeaf 16 3883253311139223321609458148669347693235597212603682293614636576116089131041854523225650847418203378439165754984212657840387008246604987967863694583557883450854694946227114427686452805669467794475261010366180220256472690309724956059911255936086146 (-559075478021623708281/125000000000000000000:ℚ) true)
private def leaf_adv350Common_79_3 : ReplayLeaf 69 9 := (decodeReplayLeaf 16 3192369995116784841673845759621461785466353968497184896803725970072677594737365263041332008532740286025430934979868123709621170353894110436675842081626290697344990738155738363453700490901204302518654322311170314667390810437559254146445927022551170 (-570980399601894996909/125000000000000000000:ℚ) true)
private def leaf_adv350Common_79_4 : ReplayLeaf 69 9 := (decodeReplayLeaf 16 3621114467194290807372327481668779886841990473982581413922831711014313288880979270429501877219470377818656997368080800390876116418955300172055458117682658233611005124766379485022608152944231847956960967196749998902188575814668488622634929533059590 (-2261396463363831977487/500000000000000000000:ℚ) true)
private def leaf_adv350Common_79_5 : ReplayLeaf 69 9 := (decodeReplayLeaf 16 2815075844262585526130054351905599028930913693860421639745045610474785881603910214725999659942720324757570158093998393227243405909936889812217399854214132434078107814728644658631366248043403557562109420483485488634697761914803093755675737428807810 (-1121474002457053047/250000000000000000:ℚ) true)
private def leaf_adv350Common_79_6 : ReplayLeaf 69 9 := (decodeReplayLeaf 16 2047439853218786258758443164632781080601929256242287040937692775616046509407005645755235126450979728680336406462408367200763303776505702473550782112549682427748174879279845489394442987346961499898055799973328988785504797365931528111906003929006210 (-1129765079360864471871/250000000000000000000:ℚ) true)
private def leaf_adv350Common_79_7 : ReplayLeaf 69 9 := (decodeReplayLeaf 16 2744897466815006015024758510532185357996364212926318769871580845821017722397160679441625341929258281701976498766939261085327668542597261580093383490950336487164730617497710715375691235112406618513161138276999823119101241828614393123860860323299458 (-278047292262358381863/62500000000000000000:ℚ) true)
private def leaf_adv350Common_79_8 : ReplayLeaf 69 9 := (decodeReplayLeaf 16 1774297404972238791886265149694103536790978384709575762869448867225729958616694628653812780620470851726295803600318925458892127441883735270774633061090628735422258131196077684499580875587244630551309366530542276261734118124438391581778964297580674 (-2249686713643450430709/500000000000000000000:ℚ) true)
private def leaf_adv350Common_79_9 : ReplayLeaf 69 9 := (decodeReplayLeaf 16 2474050039739143185876473537085813227852270801970954001441622665357786966395206898011339317966230841072720993618330417206323511291298006133088271673562100027839573083111104342041872857715201161142855222910108880549168459429747847140808680414974082 (-1111141810263415449/250000000000000000:ℚ) true)
private def leaf_adv350Common_79_10 : ReplayLeaf 69 9 := (decodeReplayLeaf 16 2720131184911652672517705044303039172963441707733356073093949739616418914043819806834668802541564712843550555354648690462967770522741494098734181022069863518708048300791960905050844421753232246535520146125140452142297650753714382389022498846359682 (-282999777046978222383/62500000000000000000:ℚ) true)
private def leaf_adv350Common_79_11 : ReplayLeaf 69 9 := (decodeReplayLeaf 16 2309986670249900157433835549626491741164238125234546422320299611654401572677696991600195911240807365977629535060435826462309828323728120550664407131197165909248951562466632424249271147316922927438453949930960804049760911042995226928659683940081794 (-46296416613330061467/10000000000000000000:ℚ) true)
private def leaf_adv350Common_79_12 : ReplayLeaf 69 9 := (decodeReplayLeaf 16 2017590981501696100521354622582975497213427409389159335666594909497841858176836844922703751830626819826347731083663788042034468020985764537131837433564006432643355320270374592477762695252985772449433295618215637427158618016136470244872959541944450 (-115693078648177578039/25000000000000000000:ℚ) true)
private def leaf_adv350Common_79_13 : ReplayLeaf 69 9 := (decodeReplayLeaf 16 3896800788993913420765557048252540383304220731825446103093580037157566517912054947425701433328618105531124986644330599267566304920976479730611269463850914819925784185902829604434001939445158642473973345225826543157575624597512885250416393299812480 (-22441036047199059/5000000000000000:ℚ) true)
private def leaf_adv350Common_79_14 : ReplayLeaf 69 9 := (decodeReplayLeaf 16 2593044690380522765764884975465096459976530512991645904936727205871147149420724256418388630063399006984946096632876588872265964750777944972389594016956338383337583668326795317236515052896750257914606373138644522573232210120531152887341445075644546 (-2178183476346628528347/500000000000000000000:ℚ) true)
private def leaf_adv350Common_79_15 : ReplayLeaf 69 9 := (decodeReplayLeaf 16 1127597394459316699633329200981038538063381289804810471797422104495015089080019792158164235223954446809839825794285906077983082798223428412990911219191280592461165513107445466704682042097824238965271273135183599151521131326877336471623502753661058 (-72245682702461747439/15625000000000000000:ℚ) true)

private def tree_adv350Common_79 : ChartTree 69 9 :=
  .split 2 false
    (.split 1 false
      (.split 0 true
        (.split 1 true
          (.leaf leaf_adv350Common_79_0)
          (.leaf leaf_adv350Common_79_1))
        (.leaf leaf_adv350Common_79_2))
      (.split 1 true
        (.leaf leaf_adv350Common_79_3)
        (.split 2 true
          (.leaf leaf_adv350Common_79_4)
          (.leaf leaf_adv350Common_79_5))))
    (.split 1 false
      (.split 0 true
        (.split 2 true
          (.split 1 true
            (.leaf leaf_adv350Common_79_6)
            (.leaf leaf_adv350Common_79_7))
          (.split 1 true
            (.leaf leaf_adv350Common_79_8)
            (.leaf leaf_adv350Common_79_9)))
        (.leaf leaf_adv350Common_79_10))
      (.split 1 true
        (.leaf leaf_adv350Common_79_11)
        (.split 2 true
          (.split 0 true
            (.split 0 false
              (.leaf leaf_adv350Common_79_12)
              (.leaf leaf_adv350Common_79_13))
            (.leaf leaf_adv350Common_79_14))
          (.leaf leaf_adv350Common_79_15))))

private theorem support_adv350Common_79 : ∀ j, ((model_adv350Common_79.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_79_0_valid : leaf_adv350Common_79_0.Valid model_adv350Common_79 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_79) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false) leaf_adv350Common_79_0 (by decide +kernel)
private theorem leaf_adv350Common_79_1_valid : leaf_adv350Common_79_1.Valid model_adv350Common_79 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_79) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_adv350Common_79_1 (by decide +kernel)
private theorem leaf_adv350Common_79_2_valid : leaf_adv350Common_79_2.Valid model_adv350Common_79 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_79) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_adv350Common_79_2 (by decide +kernel)
private theorem leaf_adv350Common_79_3_valid : leaf_adv350Common_79_3.Valid model_adv350Common_79 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_79) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) leaf_adv350Common_79_3 (by decide +kernel)
private theorem leaf_adv350Common_79_4_valid : leaf_adv350Common_79_4.Valid model_adv350Common_79 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_79) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) leaf_adv350Common_79_4 (by decide +kernel)
private theorem leaf_adv350Common_79_5_valid : leaf_adv350Common_79_5.Valid model_adv350Common_79 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_79) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_adv350Common_79_5 (by decide +kernel)
private theorem leaf_adv350Common_79_6_valid : leaf_adv350Common_79_6.Valid model_adv350Common_79 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_79) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false) leaf_adv350Common_79_6 (by decide +kernel)
private theorem leaf_adv350Common_79_7_valid : leaf_adv350Common_79_7.Valid model_adv350Common_79 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_79) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_adv350Common_79_7 (by decide +kernel)
private theorem leaf_adv350Common_79_8_valid : leaf_adv350Common_79_8.Valid model_adv350Common_79 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_79) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true false) leaf_adv350Common_79_8 (by decide +kernel)
private theorem leaf_adv350Common_79_9_valid : leaf_adv350Common_79_9.Valid model_adv350Common_79 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_79) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true true) leaf_adv350Common_79_9 (by decide +kernel)
private theorem leaf_adv350Common_79_10_valid : leaf_adv350Common_79_10.Valid model_adv350Common_79 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_79) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true true) leaf_adv350Common_79_10 (by decide +kernel)
private theorem leaf_adv350Common_79_11_valid : leaf_adv350Common_79_11.Valid model_adv350Common_79 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_79) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false) leaf_adv350Common_79_11 (by decide +kernel)
private theorem leaf_adv350Common_79_12_valid : leaf_adv350Common_79_12.Valid model_adv350Common_79 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_79) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 0 false false) leaf_adv350Common_79_12 (by decide +kernel)
private theorem leaf_adv350Common_79_13_valid : leaf_adv350Common_79_13.Valid model_adv350Common_79 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_79) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 0 false true) leaf_adv350Common_79_13 (by decide +kernel)
private theorem leaf_adv350Common_79_14_valid : leaf_adv350Common_79_14.Valid model_adv350Common_79 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_79) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) leaf_adv350Common_79_14 (by decide +kernel)
private theorem leaf_adv350Common_79_15_valid : leaf_adv350Common_79_15.Valid model_adv350Common_79 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_79) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_adv350Common_79_15 (by decide +kernel)

private theorem valid_adv350Common_79 : tree_adv350Common_79.Valid model_adv350Common_79 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_79_0_valid,leaf_adv350Common_79_1_valid⟩,leaf_adv350Common_79_2_valid⟩,⟨leaf_adv350Common_79_3_valid,⟨leaf_adv350Common_79_4_valid,leaf_adv350Common_79_5_valid⟩⟩⟩,⟨⟨⟨⟨leaf_adv350Common_79_6_valid,leaf_adv350Common_79_7_valid⟩,⟨leaf_adv350Common_79_8_valid,leaf_adv350Common_79_9_valid⟩⟩,leaf_adv350Common_79_10_valid⟩,⟨leaf_adv350Common_79_11_valid,⟨⟨⟨leaf_adv350Common_79_12_valid,leaf_adv350Common_79_13_valid⟩,leaf_adv350Common_79_14_valid⟩,leaf_adv350Common_79_15_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350Common_79 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_79.orders model_adv350Common_79.signs := by
    simpa only [model_adv350Common_79,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_79.orders model_adv350Common_79.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_79.orders model_adv350Common_79.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_79.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_79_0_valid
    · exact cap_adv350Common_79_1_valid
    · exact cap_adv350Common_79_2_valid
    · exact cap_adv350Common_79_3_valid
    · exact cap_adv350Common_79_4_valid
    · exact cap_adv350Common_79_5_valid
    · exact cap_adv350Common_79_6_valid
    · exact cap_adv350Common_79_7_valid
    · exact cap_adv350Common_79_8_valid
  have hExtra : model_adv350Common_79.extra.eval (chartPoint p X)≤model_adv350Common_79.extra.bound := by
    simp only [model_adv350Common_79,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_79.signs i (model_adv350Common_79.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_79 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_79,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_79 valid_adv350Common_79
private def model_adv350Common_80 : ChartReplay 64 10 2 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 3920155788133232620688830084917442703599708113143065457530940901516989469481699200833302252702062729366939033152586247980818324728079436085265811028622518487030699328886768329480099143760977595896438567482912432321577770107646283504781702714315386451765652065 j.val
  caps := ![cap_adv350Common_79_2,cap_adv350Common_79_7]
  extra := asRow 0 0

private def leaf_adv350Common_80_0 : ReplayLeaf 10 2 := (decodeReplayLeaf 16 2576051203504465984675259101681569342365909678999542542122230293024651134899516146450102539903716739244912848028416897663920722636033801099317450783288208524394341875780808258218951893691804162547626324717358032019472839108371627579730916050813440 (-289590020875299067413/62500000000000000000:ℚ) true)
private def leaf_adv350Common_80_1 : ReplayLeaf 10 2 := (decodeReplayLeaf 16 2729506751814389235811726178477962324411348452677878110084647791022073264028843154717397372291489346643782659990484248034577947510382983784383592825602157246700252219396845199498121213326099567386984977624056133719878556165796447203917908475347457 (-575932699548707258391/125000000000000000000:ℚ) true)

private def tree_adv350Common_80 : ChartTree 10 2 :=
  .split 1 false
    (.leaf leaf_adv350Common_80_0)
    (.leaf leaf_adv350Common_80_1)

private theorem support_adv350Common_80 : ∀ j, ((model_adv350Common_80.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_80_0_valid : leaf_adv350Common_80_0.Valid model_adv350Common_80 ((tailRatioRanges (1:ℚ)).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_80) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false false) leaf_adv350Common_80_0 (by decide +kernel)
private theorem leaf_adv350Common_80_1_valid : leaf_adv350Common_80_1.Valid model_adv350Common_80 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_80) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_adv350Common_80_1 (by decide +kernel)

private theorem valid_adv350Common_80 : tree_adv350Common_80.Valid model_adv350Common_80 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv350Common_80_0_valid,leaf_adv350Common_80_1_valid⟩

theorem middlePrimal_replay_adv350Common_80 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_80.orders model_adv350Common_80.signs := by
    simpa only [model_adv350Common_80,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_80.orders model_adv350Common_80.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_80.orders model_adv350Common_80.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_80.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_79_2_valid
    · exact cap_adv350Common_79_7_valid
  have hExtra : model_adv350Common_80.extra.eval (chartPoint p X)≤model_adv350Common_80.extra.bound := by
    simp only [model_adv350Common_80,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_80.signs i (model_adv350Common_80.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_80 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_80,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_80 valid_adv350Common_80
private def model_adv350Common_81 : ChartReplay 64 29 9 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 1245715392518527611823600230202311037982282534638590952437318065878706443882177663022244052058487981490281461306549083133211268828857917404150788514363882812952788597835007057485238713611841485786791394487260472491024321076652687367793833979584075429150357234683147544759453476481447701813551663276720220085205129419668589812305684853436658932364115979934602921849747839320482175915492694607119363290221353596860636270263722590839723863032254272358688317621331642086922596155290957978418513364600582403432829728137496429452222702107293287018405612839915696462724101244501312412591887349669221613889203293594984901218143454888182455486147901402530358941936843000618769351418381986374712233678409212980961069920121462838589175121757289770483760480823465 j.val
  caps := ![cap_adv350Common_79_0,cap_adv350Common_79_2,cap_adv350Common_79_1,cap_adv350Common_79_7,cap_adv350Common_79_5,cap_adv350Common_79_4,cap_adv350Common_79_3,cap_adv350Common_79_8,cap_adv350Common_79_6]
  extra := asRow 0 0

private def leaf_adv350Common_81_0 : ReplayLeaf 29 9 := (decodeReplayLeaf 16 1858885908594830238604370352973579585760573046213717319044251221976682993315489820146747926985660275936094384584161317166192899862488421308414078565962728012274169217947452718446124015584119983884953018415556140255033228847609133355894383148368128 (-579928005767371160049/125000000000000000000:ℚ) true)
private def leaf_adv350Common_81_1 : ReplayLeaf 29 9 := (decodeReplayLeaf 16 1928153216476655475329742448440632420563657740593768973941482838002948922806178388717551950546323474859609082506546695294785062159649749958914699820883011730410396829449566690821245548327692117547597237643080354279517442115764063958841959809097986 (-2288410701988142229777/500000000000000000000:ℚ) true)
private def leaf_adv350Common_81_2 : ReplayLeaf 29 9 := (decodeReplayLeaf 16 2237700496974383281168937227812025442251613418996954879845840949612832576813210943606406855434740765955700121448852163915236418046461970493105662892732537233931396665796515676087729450963792802912025135970618496900667373988893257690023332597039364 (-1130671085368373739171/250000000000000000000:ℚ) true)
private def leaf_adv350Common_81_3 : ReplayLeaf 29 9 := (decodeReplayLeaf 16 3087615957221006702644227268801731371662202283014203361405882775324355192444616724731885951849264511376981340048959467217573889017670922959926048051686549861200198798758447751582630208724568730696358370780527224830611864168261734448536227334443264 (-2235312168508180219767/500000000000000000000:ℚ) true)
private def leaf_adv350Common_81_4 : ReplayLeaf 29 9 := (decodeReplayLeaf 16 1773049079738995836446104609947506829842857358077632864242179939647617089959536696365452957765690866507435785753284628933514046836901684787104809722195547469878995150304104766131593035928345882321320799933686519049851350603205096650602122466611329 (-2251042134741980361381/500000000000000000000:ℚ) true)
private def leaf_adv350Common_81_5 : ReplayLeaf 29 9 := (decodeReplayLeaf 16 1774002631849828924765185535630234624390545072326727959910289218198657844541392303969476663761598893497368759971886394651894102603299319765225971610174386366902309549895264181499715507312370773859030317125312204479630207504563890501884853288747272 (-2317899473932416871377/500000000000000000000:ℚ) true)

private def tree_adv350Common_81 : ChartTree 29 9 :=
  .split 0 true
    (.split 1 true
      (.split 2 false
        (.leaf leaf_adv350Common_81_0)
        (.split 0 false
          (.leaf leaf_adv350Common_81_1)
          (.leaf leaf_adv350Common_81_2)))
      (.leaf leaf_adv350Common_81_3))
    (.split 0 false
      (.leaf leaf_adv350Common_81_4)
      (.leaf leaf_adv350Common_81_5))

private theorem support_adv350Common_81 : ∀ j, ((model_adv350Common_81.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_81_0_valid : leaf_adv350Common_81_0.Valid model_adv350Common_81 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_81) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false) leaf_adv350Common_81_0 (by decide +kernel)
private theorem leaf_adv350Common_81_1_valid : leaf_adv350Common_81_1.Valid model_adv350Common_81 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_81) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false true).bisect 0 false false) leaf_adv350Common_81_1 (by decide +kernel)
private theorem leaf_adv350Common_81_2_valid : leaf_adv350Common_81_2.Valid model_adv350Common_81 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_81) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false true).bisect 0 false true) leaf_adv350Common_81_2 (by decide +kernel)
private theorem leaf_adv350Common_81_3_valid : leaf_adv350Common_81_3.Valid model_adv350Common_81 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_81) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) leaf_adv350Common_81_3 (by decide +kernel)
private theorem leaf_adv350Common_81_4_valid : leaf_adv350Common_81_4.Valid model_adv350Common_81 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_81) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false false) leaf_adv350Common_81_4 (by decide +kernel)
private theorem leaf_adv350Common_81_5_valid : leaf_adv350Common_81_5.Valid model_adv350Common_81 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_81) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true) leaf_adv350Common_81_5 (by decide +kernel)

private theorem valid_adv350Common_81 : tree_adv350Common_81.Valid model_adv350Common_81 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350Common_81_0_valid,⟨leaf_adv350Common_81_1_valid,leaf_adv350Common_81_2_valid⟩⟩,leaf_adv350Common_81_3_valid⟩,⟨leaf_adv350Common_81_4_valid,leaf_adv350Common_81_5_valid⟩⟩

theorem middlePrimal_replay_adv350Common_81 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_81.orders model_adv350Common_81.signs := by
    simpa only [model_adv350Common_81,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_81.orders model_adv350Common_81.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_81.orders model_adv350Common_81.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_81.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_79_0_valid
    · exact cap_adv350Common_79_2_valid
    · exact cap_adv350Common_79_1_valid
    · exact cap_adv350Common_79_7_valid
    · exact cap_adv350Common_79_5_valid
    · exact cap_adv350Common_79_4_valid
    · exact cap_adv350Common_79_3_valid
    · exact cap_adv350Common_79_8_valid
    · exact cap_adv350Common_79_6_valid
  have hExtra : model_adv350Common_81.extra.eval (chartPoint p X)≤model_adv350Common_81.extra.bound := by
    simp only [model_adv350Common_81,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_81.signs i (model_adv350Common_81.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_81 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_81,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_81 valid_adv350Common_81
private def model_adv350Common_82 : ChartReplay 64 10 2 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 932197158142056803093654235171917378988772147946663583343126082999744864028428462834305285506900150377923779530046397928981200521174805367547463106329750742535242499647166088916785438299460247161135052013642336298844882604267090871821286021810858484989185437 j.val
  caps := ![cap_adv350Common_79_2,cap_adv350Common_79_7]
  extra := asRow 0 0

private def leaf_adv350Common_82_0 : ReplayLeaf 10 2 := (decodeReplayLeaf 16 2078926451793227907686310438396423419011078859221135811758337093514978957219969395754841665838447959925348955371611855447422431259583330946934004462215443234380352041674034085847551160911668514590114042032424053127036536656105678531610411982328064 (-1151119089067560221397/250000000000000000000:ℚ) true)
private def leaf_adv350Common_82_1 : ReplayLeaf 10 2 := (decodeReplayLeaf 16 2435253395920275614554946490571737434215954435455082431728199927497023176088489118332076797051993567538182107829187940295415534615822208505775885599872276259366549078379246143714203741322646893632211524028491894550444580526390469321700045754405121 (-281222276460288763971/62500000000000000000:ℚ) true)

private def tree_adv350Common_82 : ChartTree 10 2 :=
  .split 0 false
    (.leaf leaf_adv350Common_82_0)
    (.leaf leaf_adv350Common_82_1)

private theorem support_adv350Common_82 : ∀ j, ((model_adv350Common_82.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_82_0_valid : leaf_adv350Common_82_0.Valid model_adv350Common_82 ((tailRatioRanges (1:ℚ)).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_82) (R:=(tailRatioRanges (1:ℚ)).bisect 0 false false) leaf_adv350Common_82_0 (by decide +kernel)
private theorem leaf_adv350Common_82_1_valid : leaf_adv350Common_82_1.Valid model_adv350Common_82 ((tailRatioRanges (1:ℚ)).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_82) (R:=(tailRatioRanges (1:ℚ)).bisect 0 false true) leaf_adv350Common_82_1 (by decide +kernel)

private theorem valid_adv350Common_82 : tree_adv350Common_82.Valid model_adv350Common_82 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv350Common_82_0_valid,leaf_adv350Common_82_1_valid⟩

theorem middlePrimal_replay_adv350Common_82 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_82.orders model_adv350Common_82.signs := by
    simpa only [model_adv350Common_82,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_82.orders model_adv350Common_82.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_82.orders model_adv350Common_82.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_82.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_79_2_valid
    · exact cap_adv350Common_79_7_valid
  have hExtra : model_adv350Common_82.extra.eval (chartPoint p X)≤model_adv350Common_82.extra.bound := by
    simp only [model_adv350Common_82,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_82.signs i (model_adv350Common_82.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_82 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_82,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_82 valid_adv350Common_82

private def model_adv350Common_83 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![true,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 8731372269446501383821746774396956684065892020474289791666041531484772929772356760880041479133399862307 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_83_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 1016754886353829193974818651586969289090441627687900432652906558196714788648673731287311004237841013448683892096637468700530781249033611852182872006293460026243758234838449612550337183921042468998947755527100309491836534423901459701195859654529024 (-2269077317855078626941/500000000000000000000:ℚ) true)

private def tree_adv350Common_83 : ChartTree 4 0 :=
  .leaf leaf_adv350Common_83_0

private theorem support_adv350Common_83 : ∀ j, ((model_adv350Common_83.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_83_0_valid : leaf_adv350Common_83_0.Valid model_adv350Common_83 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_83) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_83_0 (by decide +kernel)

private theorem valid_adv350Common_83 : tree_adv350Common_83.Valid model_adv350Common_83 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_83_0_valid

theorem middlePrimal_replay_adv350Common_83 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![true,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_83.orders model_adv350Common_83.signs := by
    simpa only [model_adv350Common_83,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_83.orders model_adv350Common_83.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_83.orders model_adv350Common_83.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_83.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_83.extra.eval (chartPoint p X)≤model_adv350Common_83.extra.bound := by
    simp only [model_adv350Common_83,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_83.signs i (model_adv350Common_83.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_83 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_83,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_83 valid_adv350Common_83

private def model_adv350Common_84 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![true,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 6731662625678505819264751613125331122559448084159906180671673227563887000202855600044675558728564353515 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_84_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 11 268060175996796849097670445624844011616487652400152746932809545010999160912834230860114893450564894951601139774509517477006220660273551953295230655581562079456832348160 (-231870857829348004809/50000000000000000000:ℚ) true)

private def tree_adv350Common_84 : ChartTree 4 0 :=
  .leaf leaf_adv350Common_84_0

private theorem support_adv350Common_84 : ∀ j, ((model_adv350Common_84.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_84_0_valid : leaf_adv350Common_84_0.Valid model_adv350Common_84 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_84) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_84_0 (by decide +kernel)

private theorem valid_adv350Common_84 : tree_adv350Common_84.Valid model_adv350Common_84 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_84_0_valid

theorem middlePrimal_replay_adv350Common_84 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![true,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_84.orders model_adv350Common_84.signs := by
    simpa only [model_adv350Common_84,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_84.orders model_adv350Common_84.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_84.orders model_adv350Common_84.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_84.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_84.extra.eval (chartPoint p X)≤model_adv350Common_84.extra.bound := by
    simp only [model_adv350Common_84,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_84.signs i (model_adv350Common_84.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_84 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_84,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_84 valid_adv350Common_84

private def model_adv350Common_85 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 20680163546021666102809631332604163201479806689041534381601768005034366172328442937520991473757336002027 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_85_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 1143538324838371169770600695931211388953284028290991441178295580445118964399324741748499524527381294133631466250466987703240564726884445520598053803372671746693617264485400182236620644838116780720774363427627202287375041898890718725065248527249408 (-2250902182883268489/500000000000000000:ℚ) true)

private def tree_adv350Common_85 : ChartTree 4 0 :=
  .leaf leaf_adv350Common_85_0

private theorem support_adv350Common_85 : ∀ j, ((model_adv350Common_85.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_85_0_valid : leaf_adv350Common_85_0.Valid model_adv350Common_85 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_85) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_85_0 (by decide +kernel)

private theorem valid_adv350Common_85 : tree_adv350Common_85.Valid model_adv350Common_85 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_85_0_valid

theorem middlePrimal_replay_adv350Common_85 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_85.orders model_adv350Common_85.signs := by
    simpa only [model_adv350Common_85,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_85.orders model_adv350Common_85.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_85.orders model_adv350Common_85.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_85.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_85.extra.eval (chartPoint p X)≤model_adv350Common_85.extra.bound := by
    simp only [model_adv350Common_85,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_85.signs i (model_adv350Common_85.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_85 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_85,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_85 valid_adv350Common_85

private def model_adv350Common_86 : ChartReplay 64 8 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 797679287328933931046497099093799123090191340208590547995414998810325811163840684197202316809622774363488847504503547873891861836437717355258383782261118446816774111801861627807453391048136150241673376919156 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_86_0 : ReplayLeaf 8 0 := (decodeReplayLeaf 16 373175584736289259419476478068404451918876184365631211388052110190631471442588701001471357088682199408689925273773045249524781322113756543128912828042391989288657607685195422871375722904479466076027176522253201742644722770239383015964056760623104 (-2317125832943437811733/500000000000000000000:ℚ) true)

private def tree_adv350Common_86 : ChartTree 8 0 :=
  .leaf leaf_adv350Common_86_0

private theorem support_adv350Common_86 : ∀ j, ((model_adv350Common_86.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_86_0_valid : leaf_adv350Common_86_0.Valid model_adv350Common_86 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_86) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_86_0 (by decide +kernel)

private theorem valid_adv350Common_86 : tree_adv350Common_86.Valid model_adv350Common_86 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_86_0_valid

theorem middlePrimal_replay_adv350Common_86 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_86.orders model_adv350Common_86.signs := by
    simpa only [model_adv350Common_86,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_86.orders model_adv350Common_86.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_86.orders model_adv350Common_86.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_86.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_86.extra.eval (chartPoint p X)≤model_adv350Common_86.extra.bound := by
    simp only [model_adv350Common_86,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_86.signs i (model_adv350Common_86.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_86 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_86,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_86 valid_adv350Common_86

private def model_adv350Common_87 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_87_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 13 13388002088556630384487600533697728628353909434010961489762268311710299960835029486939602383492882660614574728205534192818596007553542063660273113768055935760314888542498323381191466907003471981707264 (-372107611549490786559/100000000000000000000:ℚ) true)

private def tree_adv350Common_87 : ChartTree 0 0 :=
  .leaf leaf_adv350Common_87_0

private theorem support_adv350Common_87 : ∀ j, ((model_adv350Common_87.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_87_0_valid : leaf_adv350Common_87_0.Valid model_adv350Common_87 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_87) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_87_0 (by decide +kernel)

private theorem valid_adv350Common_87 : tree_adv350Common_87.Valid model_adv350Common_87 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_87_0_valid

theorem middlePrimal_replay_adv350Common_87 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_87.orders model_adv350Common_87.signs := by
    simpa only [model_adv350Common_87,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_87.orders model_adv350Common_87.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_87.orders model_adv350Common_87.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_87.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_87.extra.eval (chartPoint p X)≤model_adv350Common_87.extra.bound := by
    simp only [model_adv350Common_87,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_87.signs i (model_adv350Common_87.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_87 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_87,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_87 valid_adv350Common_87

private def model_adv350Common_88 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_88_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 15 457375159541227360390365809040403029429451194162531573297800525737622241093053253714989758514294329633502909423642485496353902067325689942888517505582329142195299857930356281999577384413300498978822943839734354929674666562793451520 (-493584669132064182951/125000000000000000000:ℚ) true)

private def tree_adv350Common_88 : ChartTree 0 0 :=
  .leaf leaf_adv350Common_88_0

private theorem support_adv350Common_88 : ∀ j, ((model_adv350Common_88.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_88_0_valid : leaf_adv350Common_88_0.Valid model_adv350Common_88 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_88) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_88_0 (by decide +kernel)

private theorem valid_adv350Common_88 : tree_adv350Common_88.Valid model_adv350Common_88 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_88_0_valid

theorem middlePrimal_replay_adv350Common_88 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_88.orders model_adv350Common_88.signs := by
    simpa only [model_adv350Common_88,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_88.orders model_adv350Common_88.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_88.orders model_adv350Common_88.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_88.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_88.extra.eval (chartPoint p X)≤model_adv350Common_88.extra.bound := by
    simp only [model_adv350Common_88,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_88.signs i (model_adv350Common_88.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_88 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_88,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_88 valid_adv350Common_88
private def model_adv350Common_89 : ChartReplay 64 34 4 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 5421144674590751163467046054355687398824624043701206121400778395637444938074663025076957619138761177856821612712046344672686317367080868649599605497619336412110038393458769133380401484750992943413499833883054757022766256773844498593081175407516814284523336963477340335390936039368738975058395207027924407460399949605068760115946730249419630233914034965544657336274502127600329277358290615505447659378674928559497137843659899035974430921798649503010781940098366442701461144417327271060566626216276436293222530356881907001536545551369702122379939969531706902138718337766896180204455921373463367089240591256431512932377249241735269388163261722658901344141241205175540021061565363103830438315658104827952987896415643301299400420320270993401797298826840071385654446421444247136869576895017624324083570915577284304565560382556240388290945392045982678780566998825813834613225247095359724 j.val
  caps := ![cap_adv350Common_79_0,cap_adv350Common_79_1,cap_adv350Common_79_5,cap_adv350Common_79_4]
  extra := asRow 0 0

private def leaf_adv350Common_89_0 : ReplayLeaf 34 4 := (decodeReplayLeaf 16 510879016872721349371073934529911178791924283971983328716236776085427402997862794665664879449013698837777901313853352610327942817195383785910306909901762001769113634086318687255458157851352759989761583697867515904988371252329377898829120649277696 (-1154509138960122185781/250000000000000000000:ℚ) true)
private def leaf_adv350Common_89_1 : ReplayLeaf 34 4 := (decodeReplayLeaf 16 623198594362816993688331238594628063039555268761375280922684270989464689783744986117216447778298681017391804684469564077298716888148402909483813174917323982833965283022999136397590291594606790562191744764436229347841716756375875872883464165482752 (-228272246467904109189/50000000000000000000:ℚ) true)
private def leaf_adv350Common_89_2 : ReplayLeaf 34 4 := (decodeReplayLeaf 16 609721912067614150007786493556978414952363527401090110335057212986062397547205208792672990594594190018315545814996145727169152083487896239249260444537475103259186287841709910986865945451148432394855053414574308425983581764640928150530432286241024 (-2282320058659132818831/500000000000000000000:ℚ) true)
private def leaf_adv350Common_89_3 : ReplayLeaf 34 4 := (decodeReplayLeaf 16 1676548064144338468663503250045529098667384287049926436640181372484290584299119701130807198190952251499460953444131159002517534390502944849200862343162712819372684058736157444966713594996111465343803280713751842476239102411465666140348806295814403 (-226763010804109484427/50000000000000000000:ℚ) true)
private def leaf_adv350Common_89_4 : ReplayLeaf 34 4 := (decodeReplayLeaf 16 2319673680311129096907414798249669417603725604738445722533550583946957445216542661285175006675636055975598018975494493171384298321132800923090615240296727320464089002303872891829593965357537038553800485538253136489143168250181248939506905992233219 (-231147267834224056659/50000000000000000000:ℚ) true)
private def leaf_adv350Common_89_5 : ReplayLeaf 34 4 := (decodeReplayLeaf 16 1694878487914188150086417087348036130865793791628200459400923808694396068131188842170975835688051959130655192594355902533006164026012902757341589575728420265228773858663299888441266566620033650629765668063141729790064155539807981218804088812171394 (-1159022221470775437/250000000000000000:ℚ) true)
private def leaf_adv350Common_89_6 : ReplayLeaf 34 4 := (decodeReplayLeaf 16 2164107340776159344849583867431624417621520992404715222164559746930334130636930227658350284496597579082907914253365723904553993825128170649015823737866872623244588362374291054838061951539859070581544441325291527522952231768237933690045006891671682 (-2319084108371325107121/500000000000000000000:ℚ) true)

private def tree_adv350Common_89 : ChartTree 34 4 :=
  .split 1 true
    (.split 2 true
      (.split 0 true
        (.split 1 false
          (.leaf leaf_adv350Common_89_0)
          (.split 2 false
            (.leaf leaf_adv350Common_89_1)
            (.leaf leaf_adv350Common_89_2)))
        (.split 1 false
          (.leaf leaf_adv350Common_89_3)
          (.leaf leaf_adv350Common_89_4)))
      (.leaf leaf_adv350Common_89_5))
    (.leaf leaf_adv350Common_89_6)

private theorem support_adv350Common_89 : ∀ j, ((model_adv350Common_89.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_89_0_valid : leaf_adv350Common_89_0.Valid model_adv350Common_89 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_89) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false) leaf_adv350Common_89_0 (by decide +kernel)
private theorem leaf_adv350Common_89_1_valid : leaf_adv350Common_89_1.Valid model_adv350Common_89 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_89) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_adv350Common_89_1 (by decide +kernel)
private theorem leaf_adv350Common_89_2_valid : leaf_adv350Common_89_2.Valid model_adv350Common_89 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_89) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_adv350Common_89_2 (by decide +kernel)
private theorem leaf_adv350Common_89_3_valid : leaf_adv350Common_89_3.Valid model_adv350Common_89 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_89) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) leaf_adv350Common_89_3 (by decide +kernel)
private theorem leaf_adv350Common_89_4_valid : leaf_adv350Common_89_4.Valid model_adv350Common_89 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_89) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true) leaf_adv350Common_89_4 (by decide +kernel)
private theorem leaf_adv350Common_89_5_valid : leaf_adv350Common_89_5.Valid model_adv350Common_89 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_89) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) leaf_adv350Common_89_5 (by decide +kernel)
private theorem leaf_adv350Common_89_6_valid : leaf_adv350Common_89_6.Valid model_adv350Common_89 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_89) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350Common_89_6 (by decide +kernel)

private theorem valid_adv350Common_89 : tree_adv350Common_89.Valid model_adv350Common_89 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_89_0_valid,⟨leaf_adv350Common_89_1_valid,leaf_adv350Common_89_2_valid⟩⟩,⟨leaf_adv350Common_89_3_valid,leaf_adv350Common_89_4_valid⟩⟩,leaf_adv350Common_89_5_valid⟩,leaf_adv350Common_89_6_valid⟩

theorem middlePrimal_replay_adv350Common_89 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_89.orders model_adv350Common_89.signs := by
    simpa only [model_adv350Common_89,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_89.orders model_adv350Common_89.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_89.orders model_adv350Common_89.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_89.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_79_0_valid
    · exact cap_adv350Common_79_1_valid
    · exact cap_adv350Common_79_5_valid
    · exact cap_adv350Common_79_4_valid
  have hExtra : model_adv350Common_89.extra.eval (chartPoint p X)≤model_adv350Common_89.extra.bound := by
    simp only [model_adv350Common_89,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_89.signs i (model_adv350Common_89.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_89 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_89,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_89 valid_adv350Common_89
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (7/2 : ℝ)≤p) (hb : p≤(15/4 : ℝ))
    (i : Fin 11) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 11 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![1,0,2]]]
    let S : Fin 11 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,true],![true,false,true]],![![true,true,true],![true,false,true],![false,false,true]],![![true,true,true],![true,false,true],![true,false,false]],![![true,true,true],![true,false,true],![false,false,false]],![![true,true,true],![true,false,false],![true,false,true]],![![true,true,true],![true,false,false],![true,false,false]],![![true,true,true],![true,false,false],![true,true,false]],![![true,true,true],![true,false,false],![true,false,false]],![![true,true,true],![true,false,false],![false,true,false]],![![true,true,true],![true,false,false],![false,false,false]],![![true,true,true],![true,false,false],![true,false,true]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350Common_79 p ha hb X h
  · exact middlePrimal_replay_adv350Common_80 p ha hb X h
  · exact middlePrimal_replay_adv350Common_81 p ha hb X h
  · exact middlePrimal_replay_adv350Common_82 p ha hb X h
  · exact middlePrimal_replay_adv350Common_83 p ha hb X h
  · exact middlePrimal_replay_adv350Common_84 p ha hb X h
  · exact middlePrimal_replay_adv350Common_85 p ha hb X h
  · exact middlePrimal_replay_adv350Common_86 p ha hb X h
  · exact middlePrimal_replay_adv350Common_87 p ha hb X h
  · exact middlePrimal_replay_adv350Common_88 p ha hb X h
  · exact middlePrimal_replay_adv350Common_89 p ha hb X h

#print axioms solution
