-- Prove2me | solution 1 for Hlawka350.advCommonp46
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:38:35.349126+00:00
-- url     : https://prove2.me/submissions/9ffbadf7-2216-498d-b181-994084e195bd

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
private def cap_adv350Common_208_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_208_0_valid : cap_adv350Common_208_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_208_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_208_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_208_1_valid : cap_adv350Common_208_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_208_1) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_208_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_208_2_valid : cap_adv350Common_208_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_208_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_208_3 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3653087954713/5000000000000:ℚ),(26085389/100000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_208_3_valid : cap_adv350Common_208_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_208_3) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_208_4 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(728401203433/1250000000000:ℚ),(48539511/100000000:ℚ),(33210593/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_208_4_valid : cap_adv350Common_208_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_208_4) (p:=(7/2:ℚ)) (caps:=![⟨(456693084027/1250000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_208_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_208_5_valid : cap_adv350Common_208_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_208_5) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_208_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_208_6_valid : cap_adv350Common_208_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_208_6) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_208_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_208_7_valid : cap_adv350Common_208_7.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_208_7) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_208 : ChartReplay 64 103 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,true,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 171705015939897122178867329153791747504934431694253920306322595701891883549547073946251692909703953496689737602575019929799137874372747762279852560767517227398543404681957594579878132345762960899861054191673380665262573065581479749805659167523871296519506133216363977790947806450944229676994735920962594128640474684059709598160441590750376062985397560981060672210546921625140125352186378590283502486437010849563350629019529010401976066852657577896593609269047772869121859605843130139268058052393423808896524097761590481109270147916789978574027904825872077737805320181356288900989908488961191316744978819897060288292953385952642633697325611850168754470859969460415010738101228080151128013286126526473462586095605350791115961926976801796611082368955653857378516430635476491978573720815800596558689455194632323576673315560787207124472916519780639596221358067177703563217635113340718990312482439350032198583047915546824530386965567384783606620560785129763258709964412702850682163115202103077469767027383885047546058865823991488850620225463492698956019445482928939805940375214804472973046577421103051954938363906688720738415239007940111372033021194542339357036420159882511089093501061214219717925625783958796816704066658914313227220952863872132442233589343135683543643941877989020557646771433602379463788591610690950988123832639109917076855865735810598269946975274081055200874666542545512338018727472794124008500762877079459161295326871127633306703143314968468343413324480978903518172396910215663218892032688337718087787269358102753343497537070502528068667668881551594297513914363487874582891519802175301567675537356524693610169749993924961470439131859006440215966795698933941561334606809324115369994554539833986846632779116479715667122120514175360076110990555077808922669542494601625521148957971186037767577575423643025604496874718096417313555486959515038582170745263865842277196041610735882023201225069520939561968578062432621949549725480151782324211409844438390431761760072065794426999972944160752109511719863291449258875618307790157070800096495807463221729925296809299810559806986460456214964129480028552416350596251248344611602337011034061121910236874702334298396469612172588583785311649089350771845331901285699372409072383590413966905933129016765045066729664345370178507674352686919789666669147637072386033568412304759878975717752754175376174288760831661986130336807675419051299032398949263030646103442104676347087809402021288809186761570128147699316969938778172339384061645735246609302588601442402841171651806018722976855098620188574024766124557734000646940988277468123440157405429804598030852054895742503174722964959832452434215140213154945180332414586863789059352 j.val
  caps := ![cap_adv350Common_208_0,cap_adv350Common_208_1,cap_adv350Common_208_2,cap_adv350Common_208_3,cap_adv350Common_208_4,cap_adv350Common_208_5,cap_adv350Common_208_6,cap_adv350Common_208_7]
  extra := asRow 0 0

private def leaf_adv350Common_208_0 : ReplayLeaf 103 8 := (decodeReplayLeaf 16 114686462863034781682018960512021987656897160534678181729361329541077070404781586952615673710352597014834145880785808203966064791654738910676714199034941281479184248536871276311768983265127778747522082785401619854624171175701835984707237037834496 (-2261741293737281554107/500000000000000000000:ℚ) true)
private def leaf_adv350Common_208_1 : ReplayLeaf 103 8 := (decodeReplayLeaf 16 991116683422583264334252626316331343718697187160378315151696383764093848279944930553831620254441253959231037968063183665572896801738985036556145820438117511039792385744415145303675978126735354631030074504260373184617832114070325145220642778460417 (-1151507848492963452627/250000000000000000000:ℚ) true)
private def leaf_adv350Common_208_2 : ReplayLeaf 103 8 := (decodeReplayLeaf 16 2832917731787500583027606420697111426978287629360829877561164583195560583850052583066340767463871459886295826607915259489941791444924302969621563471980337925651683637783939170991433732302344434390846343923871715315497852037440145509059935050236160 (-572231535043472332563/125000000000000000000:ℚ) true)
private def leaf_adv350Common_208_3 : ReplayLeaf 103 8 := (decodeReplayLeaf 16 1743664468526794801794431811509970744035382307017746594512930496517167055556905630957522889913703753692089618972089088638637504423540556692216075640908351600914025424452706400918443272469502989534905531586377328661051475607971030383988524095328387 (-565839389550706573449/125000000000000000000:ℚ) true)
private def leaf_adv350Common_208_4 : ReplayLeaf 103 8 := (decodeReplayLeaf 16 525807867686134903935713498701078633852072444322782683399305288758460201771561664390327131282668190237764792560425658177350262617035826445380755798143827301578548987260699377416984926619014150686179080031587213239753584994927667155203426767208577 (-1120588439325936555429/250000000000000000000:ℚ) true)
private def leaf_adv350Common_208_5 : ReplayLeaf 103 8 := (decodeReplayLeaf 16 1773178715316466147878251340695711096814684353582321223411514120629653564892557356265006546885149212611709377116337623605013164283528778406971463216075152624651995889910880646071114125104871615546225514557158721877046914730559355056477919398944897 (-28134391530834689181/6250000000000000000:ℚ) true)
private def leaf_adv350Common_208_6 : ReplayLeaf 103 8 := (decodeReplayLeaf 16 1802915507087835273107380322228413512341818202897872897110944423151870259533802702874937813139721279182890701660565320562129665198904674645618347171701423707629546229874390001764499385552691610337132222033090990173474455639813621206261259172401411 (-229140722316998957373/50000000000000000000:ℚ) true)
private def leaf_adv350Common_208_7 : ReplayLeaf 103 8 := (decodeReplayLeaf 16 2222106016829593070066229192372170347777907856148297153187638267803311603640562651045209733779133349621542063596340274465069897706246938826918728450940599950353530139395042824030617062284754801971050917370941542566447286797335920621686454267298052 (-573150442799003157261/125000000000000000000:ℚ) true)
private def leaf_adv350Common_208_8 : ReplayLeaf 103 8 := (decodeReplayLeaf 16 1328731928798263442225415945862795014166105989219412026662788845731779727871624922507129282045680917777473874385369216952687562960599094476467280323355513960702712879638214566717453499030285246445747431591092946233547019522210473919207507356127491 (-573470060037690411897/125000000000000000000:ℚ) true)
private def leaf_adv350Common_208_9 : ReplayLeaf 103 8 := (decodeReplayLeaf 16 1726845183527796453075445644243513662711748476571820723498847291776327571594194782061222197820215923105500758975519369444393073193293511333563087923196164568685184501105900693197408268421269363096736079111157666997995743318559340574432441559224580 (-286648806045389796591/62500000000000000000:ℚ) true)
private def leaf_adv350Common_208_10 : ReplayLeaf 103 8 := (decodeReplayLeaf 16 2334057603273174972282894912427051052708984976934752941118859183973505260269229626154485515686085129514871319331009188295243861133248743681834380199816349665570492090295190179649858784148430055711932802013760570967012794235701797525141846667022597 (-287670913046615528673/62500000000000000000:ℚ) true)
private def leaf_adv350Common_208_11 : ReplayLeaf 103 8 := (decodeReplayLeaf 16 1068018529219947116007567234793358653479802020837962011772678857188364215373693283738822936836525188563668493907807935019914562665048599461663216215386004700615816899595506499937064417845196191348631617795858965273524803163698976722737714476167429 (-2316299553586148061741/500000000000000000000:ℚ) true)
private def leaf_adv350Common_208_12 : ReplayLeaf 103 8 := (decodeReplayLeaf 16 1167233556923443069199258373631916423659169776564699801255613080018033633760725452222701330687801261891686931342345122199344827029249581520171565861856013044475694161216633050304923060915396757176573753118748795188978381935044863295187328391360771 (-45911334733627377/10000000000000000:ℚ) true)
private def leaf_adv350Common_208_13 : ReplayLeaf 103 8 := (decodeReplayLeaf 16 1090517061089768245535550634157694603715998499897939253966399238534474048085034799523972380540720255806524831879682447050254940370940365472579947116264456267133869422281070202509155713554208690109052985548946683091036515897277476462663431133913348 (-1144230569480521825779/250000000000000000000:ℚ) true)
private def leaf_adv350Common_208_14 : ReplayLeaf 103 8 := (decodeReplayLeaf 16 2056862747395838301899766246436480596451413478990229076406591891278752768253125489412116853499652560581243924605297859597043143916549046563173852111463917172273085774420431978288224781944925517595821152253408437109027710570332142365293554592469253 (-1143463204483525003899/250000000000000000000:ℚ) true)
private def leaf_adv350Common_208_15 : ReplayLeaf 103 8 := (decodeReplayLeaf 16 1332859924623912600392589647477424684241166378422424199287969654534832912142357968899142283104768342991810221005102031546395039619291648990055559274214439016785058855554802279901303491168800424445901232689303526344997315611922053696278235297358085 (-1153046271259961598609/250000000000000000000:ℚ) true)
private def leaf_adv350Common_208_16 : ReplayLeaf 103 8 := (decodeReplayLeaf 16 862063723713175505116784545025824415434749190946509358764691041173213399913142933470191308046620379336338492196275889727506549570523880109035530008881455321429748513472249066191867166252972192267229118442445290340462248579471034470927612784492805 (-2292522412866097409079/500000000000000000000:ℚ) true)
private def leaf_adv350Common_208_17 : ReplayLeaf 103 8 := (decodeReplayLeaf 16 1089515686812923935128498636873899401921367566203495363795568372341776349512377175342276543238587802618226522890892539155508857208990956532269173967286525146277042390420843393389261395345996232687691492298167363560807330971362200164361583887220998 (-1157611874005167381093/250000000000000000000:ℚ) true)
private def leaf_adv350Common_208_18 : ReplayLeaf 103 8 := (decodeReplayLeaf 16 3347597724543834369372226709425541464945558488390464108235023423917738429721443612806974256782366423148449796078085012035182036940656308462391129297491185224488512392345137947513021791233647347256057691606756583092039902863424637367230656061071616 (-36182301827144452161/7812500000000000000:ℚ) true)
private def leaf_adv350Common_208_19 : ReplayLeaf 103 8 := (decodeReplayLeaf 16 1469440838205659497941107504730964431839683424112060915441888173167611543502207398807847242087115580150196162145136550407677400324349552596027972201636275461997820127485284871778856677898039240447191564703369989890424278356354233609910720008016128 (-573619734226771632501/125000000000000000000:ℚ) true)
private def leaf_adv350Common_208_20 : ReplayLeaf 103 8 := (decodeReplayLeaf 16 2725179340682107294945416093857203553637086771476922410958134801496623474330497125007387507390687549841772493526500934420045292806579993235203344690648011306517485348420452359627986307218972466405148852908084223524854300332507549738548310434357504 (-143355105992156608671/31250000000000000000:ℚ) true)
private def leaf_adv350Common_208_21 : ReplayLeaf 103 8 := (decodeReplayLeaf 16 2489715107067969370983238062281208969241882533382609096761217887330735753234491212760043152184940242622570919940332888909184168776863654453532681923460129483989163093413456909689415338821540775206284082655236310963041613209612342480925378259026176 (-1140449485785993623553/250000000000000000000:ℚ) true)
private def leaf_adv350Common_208_22 : ReplayLeaf 103 8 := (decodeReplayLeaf 16 1567358624538784049052564623377011911304958351217181911897410340067616264072902235618676919711897009182889038030938744217441767675280889739002515872970112000967452829713796743324622001720266146730477533698472752797116674921472399432124525726789888 (-23145008889616491/5000000000000000:ℚ) true)
private def leaf_adv350Common_208_23 : ReplayLeaf 103 8 := (decodeReplayLeaf 16 1275893696836456607550251514575616090161172990495714467615267136885682171127334696838952869224694845480587530336919417194917189314116624210759134806129447158680186819172118513804031474962788382693337341960688568602028174315457768796221082130546945 (-462021450186927648921/100000000000000000000:ℚ) true)
private def leaf_adv350Common_208_24 : ReplayLeaf 103 8 := (decodeReplayLeaf 15 776537353629669763968261314948964609581716931258727563898493880936130666960976989532157443240724367067985666165072001715763982460843590404599135684887033229879226105208282968759319934999194136811426472218675087222588227462346400007 (-2310568735685821010427/500000000000000000000:ℚ) true)
private def leaf_adv350Common_208_25 : ReplayLeaf 103 8 := (decodeReplayLeaf 16 37395241488495026136399304651340109014423025511236938938642124600931912420074013212938510969684391206412164359589286293867381797720383149656182099847116769836355287999685577234053791711908798856312983385276017140101798693003453512408510998728834 (-90844719162908768073/20000000000000000000:ℚ) true)
private def leaf_adv350Common_208_26 : ReplayLeaf 103 8 := (decodeReplayLeaf 11 2141591675072003421381263400137451004170458374275274184941269241780306833212211176836172704612308636039747766447217422077972550605610521303747704243912130822312874311941 (-2271238081959553963293/500000000000000000000:ℚ) true)

private def tree_adv350Common_208 : ChartTree 103 8 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv350Common_208_0)
          (.leaf leaf_adv350Common_208_1))
        (.split 0 false
          (.leaf leaf_adv350Common_208_2)
          (.leaf leaf_adv350Common_208_3)))
      (.split 0 false
        (.split 1 false
          (.leaf leaf_adv350Common_208_4)
          (.leaf leaf_adv350Common_208_5))
        (.split 1 false
          (.split 2 true
            (.split 2 false
              (.split 0 false
                (.leaf leaf_adv350Common_208_6)
                (.leaf leaf_adv350Common_208_7))
              (.split 0 false
                (.leaf leaf_adv350Common_208_8)
                (.leaf leaf_adv350Common_208_9)))
            (.split 2 false
              (.leaf leaf_adv350Common_208_10)
              (.leaf leaf_adv350Common_208_11)))
          (.split 2 false
            (.split 2 true
              (.split 0 false
                (.leaf leaf_adv350Common_208_12)
                (.leaf leaf_adv350Common_208_13))
              (.leaf leaf_adv350Common_208_14))
            (.split 2 true
              (.leaf leaf_adv350Common_208_15)
              (.leaf leaf_adv350Common_208_16))))))
    (.split 0 true
      (.split 1 false
        (.leaf leaf_adv350Common_208_17)
        (.split 0 false
          (.split 2 true
            (.split 2 false
              (.leaf leaf_adv350Common_208_18)
              (.split 1 false
                (.leaf leaf_adv350Common_208_19)
                (.leaf leaf_adv350Common_208_20)))
            (.split 2 false
              (.leaf leaf_adv350Common_208_21)
              (.leaf leaf_adv350Common_208_22)))
          (.leaf leaf_adv350Common_208_23)))
      (.split 1 false
        (.leaf leaf_adv350Common_208_24)
        (.split 0 false
          (.leaf leaf_adv350Common_208_25)
          (.leaf leaf_adv350Common_208_26))))

private theorem support_adv350Common_208 : ∀ j, ((model_adv350Common_208.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_208_0_valid : leaf_adv350Common_208_0.Valid model_adv350Common_208 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_208) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_adv350Common_208_0 (by decide +kernel)
private theorem leaf_adv350Common_208_1_valid : leaf_adv350Common_208_1.Valid model_adv350Common_208 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_208) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv350Common_208_1 (by decide +kernel)
private theorem leaf_adv350Common_208_2_valid : leaf_adv350Common_208_2.Valid model_adv350Common_208 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_208) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv350Common_208_2 (by decide +kernel)
private theorem leaf_adv350Common_208_3_valid : leaf_adv350Common_208_3.Valid model_adv350Common_208 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_208) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv350Common_208_3 (by decide +kernel)
private theorem leaf_adv350Common_208_4_valid : leaf_adv350Common_208_4.Valid model_adv350Common_208 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_208) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false).bisect 1 false false) leaf_adv350Common_208_4 (by decide +kernel)
private theorem leaf_adv350Common_208_5_valid : leaf_adv350Common_208_5.Valid model_adv350Common_208 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_208) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false).bisect 1 false true) leaf_adv350Common_208_5 (by decide +kernel)
private theorem leaf_adv350Common_208_6_valid : leaf_adv350Common_208_6.Valid model_adv350Common_208 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_208) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 false false) leaf_adv350Common_208_6 (by decide +kernel)
private theorem leaf_adv350Common_208_7_valid : leaf_adv350Common_208_7.Valid model_adv350Common_208 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_208) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_adv350Common_208_7 (by decide +kernel)
private theorem leaf_adv350Common_208_8_valid : leaf_adv350Common_208_8.Valid model_adv350Common_208 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_208) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false true).bisect 0 false false) leaf_adv350Common_208_8 (by decide +kernel)
private theorem leaf_adv350Common_208_9_valid : leaf_adv350Common_208_9.Valid model_adv350Common_208 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_208) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false true).bisect 0 false true) leaf_adv350Common_208_9 (by decide +kernel)
private theorem leaf_adv350Common_208_10_valid : leaf_adv350Common_208_10.Valid model_adv350Common_208 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_208) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 true true).bisect 2 false false) leaf_adv350Common_208_10 (by decide +kernel)
private theorem leaf_adv350Common_208_11_valid : leaf_adv350Common_208_11.Valid model_adv350Common_208 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_208) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 true true).bisect 2 false true) leaf_adv350Common_208_11 (by decide +kernel)
private theorem leaf_adv350Common_208_12_valid : leaf_adv350Common_208_12.Valid model_adv350Common_208 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_208) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false false) leaf_adv350Common_208_12 (by decide +kernel)
private theorem leaf_adv350Common_208_13_valid : leaf_adv350Common_208_13.Valid model_adv350Common_208 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_208) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false true) leaf_adv350Common_208_13 (by decide +kernel)
private theorem leaf_adv350Common_208_14_valid : leaf_adv350Common_208_14.Valid model_adv350Common_208 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_208) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 2 true true) leaf_adv350Common_208_14 (by decide +kernel)
private theorem leaf_adv350Common_208_15_valid : leaf_adv350Common_208_15.Valid model_adv350Common_208 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_208) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 2 true false) leaf_adv350Common_208_15 (by decide +kernel)
private theorem leaf_adv350Common_208_16_valid : leaf_adv350Common_208_16.Valid model_adv350Common_208 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_208) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 2 true true) leaf_adv350Common_208_16 (by decide +kernel)
private theorem leaf_adv350Common_208_17_valid : leaf_adv350Common_208_17.Valid model_adv350Common_208 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_208) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) leaf_adv350Common_208_17 (by decide +kernel)
private theorem leaf_adv350Common_208_18_valid : leaf_adv350Common_208_18.Valid model_adv350Common_208 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_208) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false false) leaf_adv350Common_208_18 (by decide +kernel)
private theorem leaf_adv350Common_208_19_valid : leaf_adv350Common_208_19.Valid model_adv350Common_208 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_208) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false true).bisect 1 false false) leaf_adv350Common_208_19 (by decide +kernel)
private theorem leaf_adv350Common_208_20_valid : leaf_adv350Common_208_20.Valid model_adv350Common_208 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_208) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false true).bisect 1 false true) leaf_adv350Common_208_20 (by decide +kernel)
private theorem leaf_adv350Common_208_21_valid : leaf_adv350Common_208_21.Valid model_adv350Common_208 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_208) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 2 false false) leaf_adv350Common_208_21 (by decide +kernel)
private theorem leaf_adv350Common_208_22_valid : leaf_adv350Common_208_22.Valid model_adv350Common_208 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_208) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 2 false true) leaf_adv350Common_208_22 (by decide +kernel)
private theorem leaf_adv350Common_208_23_valid : leaf_adv350Common_208_23.Valid model_adv350Common_208 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_208) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv350Common_208_23 (by decide +kernel)
private theorem leaf_adv350Common_208_24_valid : leaf_adv350Common_208_24.Valid model_adv350Common_208 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_208) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false false) leaf_adv350Common_208_24 (by decide +kernel)
private theorem leaf_adv350Common_208_25_valid : leaf_adv350Common_208_25.Valid model_adv350Common_208 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_208) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 0 false false) leaf_adv350Common_208_25 (by decide +kernel)
private theorem leaf_adv350Common_208_26_valid : leaf_adv350Common_208_26.Valid model_adv350Common_208 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_208) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 0 false true) leaf_adv350Common_208_26 (by decide +kernel)

private theorem valid_adv350Common_208 : tree_adv350Common_208.Valid model_adv350Common_208 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_208_0_valid,leaf_adv350Common_208_1_valid⟩,⟨leaf_adv350Common_208_2_valid,leaf_adv350Common_208_3_valid⟩⟩,⟨⟨leaf_adv350Common_208_4_valid,leaf_adv350Common_208_5_valid⟩,⟨⟨⟨⟨leaf_adv350Common_208_6_valid,leaf_adv350Common_208_7_valid⟩,⟨leaf_adv350Common_208_8_valid,leaf_adv350Common_208_9_valid⟩⟩,⟨leaf_adv350Common_208_10_valid,leaf_adv350Common_208_11_valid⟩⟩,⟨⟨⟨leaf_adv350Common_208_12_valid,leaf_adv350Common_208_13_valid⟩,leaf_adv350Common_208_14_valid⟩,⟨leaf_adv350Common_208_15_valid,leaf_adv350Common_208_16_valid⟩⟩⟩⟩⟩,⟨⟨leaf_adv350Common_208_17_valid,⟨⟨⟨leaf_adv350Common_208_18_valid,⟨leaf_adv350Common_208_19_valid,leaf_adv350Common_208_20_valid⟩⟩,⟨leaf_adv350Common_208_21_valid,leaf_adv350Common_208_22_valid⟩⟩,leaf_adv350Common_208_23_valid⟩⟩,⟨leaf_adv350Common_208_24_valid,⟨leaf_adv350Common_208_25_valid,leaf_adv350Common_208_26_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350Common_208 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_208.orders model_adv350Common_208.signs := by
    simpa only [model_adv350Common_208,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_208.orders model_adv350Common_208.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_208.orders model_adv350Common_208.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_208.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_208_0_valid
    · exact cap_adv350Common_208_1_valid
    · exact cap_adv350Common_208_2_valid
    · exact cap_adv350Common_208_3_valid
    · exact cap_adv350Common_208_4_valid
    · exact cap_adv350Common_208_5_valid
    · exact cap_adv350Common_208_6_valid
    · exact cap_adv350Common_208_7_valid
  have hExtra : model_adv350Common_208.extra.eval (chartPoint p X)≤model_adv350Common_208.extra.bound := by
    simp only [model_adv350Common_208,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_208.signs i (model_adv350Common_208.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_208 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_208,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_208 valid_adv350Common_208
private def cap_adv350Common_209_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(10483721/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_209_4_valid : cap_adv350Common_209_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_209_4) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_209_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_209_5_valid : cap_adv350Common_209_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_209_5) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_209_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_209_7_valid : cap_adv350Common_209_7.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_209_7) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_209 : ChartReplay 64 36 9 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 42542063038008887713520849846805223053415659437494572042738221085990578451041716121483624275609216349072336314754027338204978939180414253732714684847802139634126513698732887233520413704376589801329798654757911693744924739913845039191735551991053599417446087615632399244040674864433506297463011361420550812189353096579250727631439803744325393498822681678029440839386123246338679605636636560212684684808880827333002759077582203431669893123625828854034653528202343689444482006282853489949045007987630499591737441371539111587668483707418714697546493156425272286320876759864428176204315323402885568232803192788522033432213277097893023147275187173644477196203181440097250534408320114557467839689930108295694097522721623179020018835536168190535214014007349109613337309267951112382507935670654886132011098903853743802694047878783875658712010101156467251989507156245755352628486586645595750933220510702528064050310661487601160543347632722741 j.val
  caps := ![cap_adv350Common_208_0,cap_adv350Common_208_1,cap_adv350Common_208_2,cap_adv350Common_208_6,cap_adv350Common_209_4,cap_adv350Common_209_5,cap_adv350Common_208_5,cap_adv350Common_209_7,cap_adv350Common_208_7]
  extra := asRow 0 0

private def leaf_adv350Common_209_0 : ReplayLeaf 36 9 := (decodeReplayLeaf 16 525799532668094087034497012451776880849738979741402859355355739776230787325387552807530793448308098880150786946775217943696680700838817767332962073301382855021473183707493810297813211223265548040790597288564142007068181172967751988867696386212096 (-111516946638975518637/25000000000000000000:ℚ) true)
private def leaf_adv350Common_209_1 : ReplayLeaf 36 9 := (decodeReplayLeaf 16 3447408133004779092494972698580790661761185162111416500113240596959135872088373921746233204959927334945856662563872009356544586871140164915346262152030810044689123515452820221727630040065810399486850856290450756180369112471029649595880141487177984 (-2246063653177501273197/500000000000000000000:ℚ) true)
private def leaf_adv350Common_209_2 : ReplayLeaf 36 9 := (decodeReplayLeaf 16 2479122002404878045113143311977965479759106006739331246013622284272063901243806748355755117362935934945213672684278589265409479854711830645784697364051509442263394790500918024106523256364325151608305930942174774527664374143290657377742203743367297 (-1143379901260623615063/250000000000000000000:ℚ) true)
private def leaf_adv350Common_209_3 : ReplayLeaf 36 9 := (decodeReplayLeaf 16 1064725780342810322561197772174514952581522919737414552331709402289191379910275886913138334379875004417470682710067573233318643176678152759797540049851963349689641218405592857877796011227819936664384380719049515312307585180404761781895802049057028 (-579697052948000344533/125000000000000000000:ℚ) true)
private def leaf_adv350Common_209_4 : ReplayLeaf 36 9 := (decodeReplayLeaf 16 3165036058812007198780436109914011683781308863910634982576529883489786890003642002050139196247784337309029326840078968066229318611858066850228828673760072341272819743352271496385295182777048755538554664155406345517561769965839565952439047759732867 (-137926840916348289/31250000000000000:ℚ) true)
private def leaf_adv350Common_209_5 : ReplayLeaf 36 9 := (decodeReplayLeaf 16 2627339773283912005223307432097453489098409541097174585734572538985938210674229100839091991305108313016129085458144474693638101313390421068448479722733849271836153014307986612464283530569299477407816834291577300372743678639221820118791259410370822 (-452891510462256186813/100000000000000000000:ℚ) true)
private def leaf_adv350Common_209_6 : ReplayLeaf 36 9 := (decodeReplayLeaf 16 1053589102268783253547758763986952761937707406719431420386711642345375476814295362879719410644278853998825617091080978269436829850305601985243437933716953093342550381825812351844597246252080739341634368852759190055138306613185124609618525187363079 (-1124320517431777128069/250000000000000000000:ℚ) true)
private def leaf_adv350Common_209_7 : ReplayLeaf 36 9 := (decodeReplayLeaf 16 2819177376405953390642270883146016334207777227838784024754893085817903361364027760325553533835404339950238975235957313037871643090856498988438607447311168014606928594435503155868618777156870441453989472147028593289481626592434441951261841234690311 (-576394899256428875241/125000000000000000000:ℚ) true)
private def leaf_adv350Common_209_8 : ReplayLeaf 36 9 := (decodeReplayLeaf 13 20634333473257327814762785709076753932778069954685270046175092489526454848164747158679296764634628261294554904782109905001799201683728798930510553713564141684215436717480132601245473269644139217125636 (-2309145261579723505437/500000000000000000000:ℚ) true)

private def tree_adv350Common_209 : ChartTree 36 9 :=
  .split 1 true
    (.split 0 false
      (.split 0 true
        (.split 1 false
          (.leaf leaf_adv350Common_209_0)
          (.leaf leaf_adv350Common_209_1))
        (.leaf leaf_adv350Common_209_2))
      (.split 1 false
        (.leaf leaf_adv350Common_209_3)
        (.split 0 true
          (.leaf leaf_adv350Common_209_4)
          (.leaf leaf_adv350Common_209_5))))
    (.split 0 false
      (.split 1 false
        (.leaf leaf_adv350Common_209_6)
        (.leaf leaf_adv350Common_209_7))
      (.leaf leaf_adv350Common_209_8))

private theorem support_adv350Common_209 : ∀ j, ((model_adv350Common_209.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_209_0_valid : leaf_adv350Common_209_0.Valid model_adv350Common_209 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_209) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false) leaf_adv350Common_209_0 (by decide +kernel)
private theorem leaf_adv350Common_209_1_valid : leaf_adv350Common_209_1.Valid model_adv350Common_209 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_209) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true) leaf_adv350Common_209_1 (by decide +kernel)
private theorem leaf_adv350Common_209_2_valid : leaf_adv350Common_209_2.Valid model_adv350Common_209 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_209) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true true) leaf_adv350Common_209_2 (by decide +kernel)
private theorem leaf_adv350Common_209_3_valid : leaf_adv350Common_209_3.Valid model_adv350Common_209 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_209) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_adv350Common_209_3 (by decide +kernel)
private theorem leaf_adv350Common_209_4_valid : leaf_adv350Common_209_4.Valid model_adv350Common_209 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_209) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false) leaf_adv350Common_209_4 (by decide +kernel)
private theorem leaf_adv350Common_209_5_valid : leaf_adv350Common_209_5.Valid model_adv350Common_209 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_209) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true) leaf_adv350Common_209_5 (by decide +kernel)
private theorem leaf_adv350Common_209_6_valid : leaf_adv350Common_209_6.Valid model_adv350Common_209 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_209) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false false) leaf_adv350Common_209_6 (by decide +kernel)
private theorem leaf_adv350Common_209_7_valid : leaf_adv350Common_209_7.Valid model_adv350Common_209 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_209) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true) leaf_adv350Common_209_7 (by decide +kernel)
private theorem leaf_adv350Common_209_8_valid : leaf_adv350Common_209_8.Valid model_adv350Common_209 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_209) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true) leaf_adv350Common_209_8 (by decide +kernel)

private theorem valid_adv350Common_209 : tree_adv350Common_209.Valid model_adv350Common_209 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_209_0_valid,leaf_adv350Common_209_1_valid⟩,leaf_adv350Common_209_2_valid⟩,⟨leaf_adv350Common_209_3_valid,⟨leaf_adv350Common_209_4_valid,leaf_adv350Common_209_5_valid⟩⟩⟩,⟨⟨leaf_adv350Common_209_6_valid,leaf_adv350Common_209_7_valid⟩,leaf_adv350Common_209_8_valid⟩⟩

theorem middlePrimal_replay_adv350Common_209 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_209.orders model_adv350Common_209.signs := by
    simpa only [model_adv350Common_209,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_209.orders model_adv350Common_209.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_209.orders model_adv350Common_209.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_209.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_208_0_valid
    · exact cap_adv350Common_208_1_valid
    · exact cap_adv350Common_208_2_valid
    · exact cap_adv350Common_208_6_valid
    · exact cap_adv350Common_209_4_valid
    · exact cap_adv350Common_209_5_valid
    · exact cap_adv350Common_208_5_valid
    · exact cap_adv350Common_209_7_valid
    · exact cap_adv350Common_208_7_valid
  have hExtra : model_adv350Common_209.extra.eval (chartPoint p X)≤model_adv350Common_209.extra.bound := by
    simp only [model_adv350Common_209,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_209.signs i (model_adv350Common_209.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_209 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_209,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_209 valid_adv350Common_209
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
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![true,false,false]],![![true,true,true],![true,true,true],![false,false,false]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350Common_208 p ha hb X h
  · exact middlePrimal_replay_adv350Common_209 p ha hb X h

#print axioms solution
