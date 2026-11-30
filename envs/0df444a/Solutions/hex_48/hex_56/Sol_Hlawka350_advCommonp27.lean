-- Prove2me | solution 1 for Hlawka350.advCommonp27
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:32:54.36778+00:00
-- url     : https://prove2.me/submissions/ecb6e7ce-57f8-4d49-b350-cf33a5fe7114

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
private def cap_adv350Common_73_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_73_0_valid : cap_adv350Common_73_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_73_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_73_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_73_1_valid : cap_adv350Common_73_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_73_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_73_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_73_2_valid : cap_adv350Common_73_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_73_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_73_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_73_3_valid : cap_adv350Common_73_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_73_3) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_73_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_73_4_valid : cap_adv350Common_73_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_73_4) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_73_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(10483721/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_73_5_valid : cap_adv350Common_73_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_73_5) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_73_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_73_6_valid : cap_adv350Common_73_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_73_6) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_73 : ChartReplay 64 50 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 11810742904473975602406582628430533346436061047439724245838609904557610877011492479781373040643475250564978739065311066700252836917902125890538372810350737289661725657866241773566433341227455891960674784598245904503362694895709821630692734061962244286297748165686973574161380878819007254820551246587560566240325234714268260127130261291460645437767670290704886743630423228832208075107257535948836056512771041389589754868832840769768090211694243363206457630814166693184536481556519065834928972784714677597481592333122652627887452221385434041892615044485127234650531845053398742277114346871471623568657944871600604411792944983672272846460797779165424239015217959898198280212622585426295080697339411067621177083807363555769926248433671310741061707713464526652746395676450716345130489047786633078355572035748529384358554242364472869007826148128147483013333866729839814980781364961990254987463092029855551978835058738220203287422451028406190280373129623250741011800428823908993763853792537509831536729786915835608084304175798646053988863502745275926142754056374582526585713670383842085033009668559383161768706638845869499932565672404946928668505379360536957240937643615991267016527400008313931154594917307047532890197329227246374164017111147041293310212454065143352496003830508617540914074221205205957 j.val
  caps := ![cap_adv350Common_73_0,cap_adv350Common_73_1,cap_adv350Common_73_2,cap_adv350Common_73_3,cap_adv350Common_73_4,cap_adv350Common_73_5,cap_adv350Common_73_6]
  extra := asRow 0 0

private def leaf_adv350Common_73_0 : ReplayLeaf 50 7 := (decodeReplayLeaf 16 303486967739418957672012758049998599817075341335675886927851652811812777879984001916085379793565282563251151358945192839093599255711175087837792013736623698962007053325975793663045623713393927794068925554265261776284583807184964582070386656092416 (-281910926895755728773/62500000000000000000:ℚ) true)
private def leaf_adv350Common_73_1 : ReplayLeaf 50 7 := (decodeReplayLeaf 16 435850883130996278286083526836160202381644680131001052776886724200908625278327166743278808482704024912491653984150187247762698402817438107926758176187940374913543197208247951909497054921292854131452638667066100302852126651295317868303802400497793 (-559182559964688624213/125000000000000000000:ℚ) true)
private def leaf_adv350Common_73_2 : ReplayLeaf 50 7 := (decodeReplayLeaf 16 1337267508210977443576173403017139007830217286425828450407283395201936649005003929169149071433031564004376638851582147683419915598003773871515892552372886755334246469586502016388631901850472731080850057191157316742456231180299642950054115799572737 (-1157771470169733795639/250000000000000000000:ℚ) true)
private def leaf_adv350Common_73_3 : ReplayLeaf 50 7 := (decodeReplayLeaf 16 986262889854073826427920518634857785998153006974588261560002827582681110602889402274029105285591982219034995732826515056676714021366338186242700276995636741292696186284159399152042824443465621414942014858929284858495959597105693249228380875661571 (-572546013797786239449/125000000000000000000:ℚ) true)
private def leaf_adv350Common_73_4 : ReplayLeaf 50 7 := (decodeReplayLeaf 16 1408460153166433230979834932470657743247781404279685396906438679108787138286943394528979304152995734704228389288711294388529938519322355876496653583163951421812893519305057075395468199895702878776534306620745699306472362124195808691422824505434372 (-72112810175184971511/15625000000000000000:ℚ) true)
private def leaf_adv350Common_73_5 : ReplayLeaf 50 7 := (decodeReplayLeaf 16 1102098646798670260364135819081094547685320546614931688815603470025235977101310377519979970321819104775289153414779061744290302648395572641572865405527954268644719608261345545544357888075028991734461608112629872017800215564351621912470267129118981 (-288027135564082905051/62500000000000000000:ℚ) true)
private def leaf_adv350Common_73_6 : ReplayLeaf 50 7 := (decodeReplayLeaf 16 367530250970121275191281275170754922994481493802920927757503225324996849033871860502340836333583141473769772900214108398435494155638017909211515148347680556816031302412469526217536674814403923883034066966709076841989218034710051800133679156850945 (-1158522389675238546273/250000000000000000000:ℚ) true)
private def leaf_adv350Common_73_7 : ReplayLeaf 50 7 := (decodeReplayLeaf 16 1775536744014156212944393245725589051523911426189403291607052112448035537150159070773952457302183070337069996611972200656786452258312076070538081764121254789322528524197925356271853668336524014370019960236240757155040800660296947424244424149881089 (-228405042058855758417/50000000000000000000:ℚ) true)
private def leaf_adv350Common_73_8 : ReplayLeaf 50 7 := (decodeReplayLeaf 16 987813359491306574423551120672794823761772991296165211520962976612157765792337315778088722670786502226312175050038393311816424665749286193120116262631838824896463979950107250305164520931527542608431779518931732331038279178664992489603101174153477 (-115988897366413592853/25000000000000000000:ℚ) true)
private def leaf_adv350Common_73_9 : ReplayLeaf 50 7 := (decodeReplayLeaf 16 1917749446957754262105432047791344644400419985765385098965591702413498108827913761015550745164262809969899372572199950726147946696268672180466898491149977408421826462168493191147502344929579357050263821571566114057393959126987224408602870223249669 (-559271016442793120319/125000000000000000000:ℚ) true)
private def leaf_adv350Common_73_10 : ReplayLeaf 50 7 := (decodeReplayLeaf 16 814376324525317195704268218587545088866260051735991071835877651740586521025238263060016848713080281924941385153059744816467452458720020421943494412313744005635442626637941044274555008067512182194385255374062650242518849056148844218233947586851077 (-2318585940558715723233/500000000000000000000:ℚ) true)
private def leaf_adv350Common_73_11 : ReplayLeaf 50 7 := (decodeReplayLeaf 16 2704754509207049198041003345155427844466861690140061152035655733572960878227570745395661221896734353197310068651972433197701419424661421697450713646638869236374468731322120657483215688006142656045150013761538229725204404949358895376000196083818757 (-556709194005371792919/125000000000000000000:ℚ) true)
private def leaf_adv350Common_73_12 : ReplayLeaf 50 7 := (decodeReplayLeaf 16 1488082861415588958840084540117241090501418936610990206071810008156706725582793455956876425762653545231241691693752461806037397174456231487395813577656823504497711811674157505739365337413834619805337864217438042479401062695717575484462653507502214 (-461945036398152602103/100000000000000000000:ℚ) true)

private def tree_adv350Common_73 : ChartTree 50 7 :=
  .split 1 true
    (.split 2 false
      (.split 0 false
        (.split 1 false
          (.split 0 true
            (.leaf leaf_adv350Common_73_0)
            (.leaf leaf_adv350Common_73_1))
          (.leaf leaf_adv350Common_73_2))
        (.split 1 false
          (.split 0 true
            (.leaf leaf_adv350Common_73_3)
            (.leaf leaf_adv350Common_73_4))
          (.leaf leaf_adv350Common_73_5)))
      (.split 0 false
        (.split 1 false
          (.leaf leaf_adv350Common_73_6)
          (.leaf leaf_adv350Common_73_7))
        (.split 2 true
          (.split 1 false
            (.leaf leaf_adv350Common_73_8)
            (.leaf leaf_adv350Common_73_9))
          (.split 1 false
            (.leaf leaf_adv350Common_73_10)
            (.leaf leaf_adv350Common_73_11)))))
    (.leaf leaf_adv350Common_73_12)

private theorem support_adv350Common_73 : ∀ j, ((model_adv350Common_73.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_73_0_valid : leaf_adv350Common_73_0.Valid model_adv350Common_73 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_73) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false) leaf_adv350Common_73_0 (by decide +kernel)
private theorem leaf_adv350Common_73_1_valid : leaf_adv350Common_73_1.Valid model_adv350Common_73 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_73) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_adv350Common_73_1 (by decide +kernel)
private theorem leaf_adv350Common_73_2_valid : leaf_adv350Common_73_2.Valid model_adv350Common_73 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_73) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) leaf_adv350Common_73_2 (by decide +kernel)
private theorem leaf_adv350Common_73_3_valid : leaf_adv350Common_73_3.Valid model_adv350Common_73 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_73) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 0 true false) leaf_adv350Common_73_3 (by decide +kernel)
private theorem leaf_adv350Common_73_4_valid : leaf_adv350Common_73_4.Valid model_adv350Common_73 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_73) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 0 true true) leaf_adv350Common_73_4 (by decide +kernel)
private theorem leaf_adv350Common_73_5_valid : leaf_adv350Common_73_5.Valid model_adv350Common_73 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_73) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true) leaf_adv350Common_73_5 (by decide +kernel)
private theorem leaf_adv350Common_73_6_valid : leaf_adv350Common_73_6.Valid model_adv350Common_73 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_73) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 1 false false) leaf_adv350Common_73_6 (by decide +kernel)
private theorem leaf_adv350Common_73_7_valid : leaf_adv350Common_73_7.Valid model_adv350Common_73 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_73) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 1 false true) leaf_adv350Common_73_7 (by decide +kernel)
private theorem leaf_adv350Common_73_8_valid : leaf_adv350Common_73_8.Valid model_adv350Common_73 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_73) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 1 false false) leaf_adv350Common_73_8 (by decide +kernel)
private theorem leaf_adv350Common_73_9_valid : leaf_adv350Common_73_9.Valid model_adv350Common_73 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_73) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 1 false true) leaf_adv350Common_73_9 (by decide +kernel)
private theorem leaf_adv350Common_73_10_valid : leaf_adv350Common_73_10.Valid model_adv350Common_73 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_73) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 1 false false) leaf_adv350Common_73_10 (by decide +kernel)
private theorem leaf_adv350Common_73_11_valid : leaf_adv350Common_73_11.Valid model_adv350Common_73 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_73) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 1 false true) leaf_adv350Common_73_11 (by decide +kernel)
private theorem leaf_adv350Common_73_12_valid : leaf_adv350Common_73_12.Valid model_adv350Common_73 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_73) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350Common_73_12 (by decide +kernel)

private theorem valid_adv350Common_73 : tree_adv350Common_73.Valid model_adv350Common_73 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv350Common_73_0_valid,leaf_adv350Common_73_1_valid⟩,leaf_adv350Common_73_2_valid⟩,⟨⟨leaf_adv350Common_73_3_valid,leaf_adv350Common_73_4_valid⟩,leaf_adv350Common_73_5_valid⟩⟩,⟨⟨leaf_adv350Common_73_6_valid,leaf_adv350Common_73_7_valid⟩,⟨⟨leaf_adv350Common_73_8_valid,leaf_adv350Common_73_9_valid⟩,⟨leaf_adv350Common_73_10_valid,leaf_adv350Common_73_11_valid⟩⟩⟩⟩,leaf_adv350Common_73_12_valid⟩

theorem middlePrimal_replay_adv350Common_73 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_73.orders model_adv350Common_73.signs := by
    simpa only [model_adv350Common_73,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_73.orders model_adv350Common_73.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_73.orders model_adv350Common_73.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_73.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_73_0_valid
    · exact cap_adv350Common_73_1_valid
    · exact cap_adv350Common_73_2_valid
    · exact cap_adv350Common_73_3_valid
    · exact cap_adv350Common_73_4_valid
    · exact cap_adv350Common_73_5_valid
    · exact cap_adv350Common_73_6_valid
  have hExtra : model_adv350Common_73.extra.eval (chartPoint p X)≤model_adv350Common_73.extra.bound := by
    simp only [model_adv350Common_73,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_73.signs i (model_adv350Common_73.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_73 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_73,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_73 valid_adv350Common_73
private def cap_adv350Common_74_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_74_1_valid : cap_adv350Common_74_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_74_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_74 : ChartReplay 64 9 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 36154414837401078756013277885426972899217739495833602084395855350006972834808782868313427039213740244019344835886340812166081022914476073222502661040961321012077710717883449271504873972140862676764055101672003921514174569506374091551 j.val
  caps := ![cap_adv350Common_73_0,cap_adv350Common_74_1,cap_adv350Common_73_2,cap_adv350Common_73_1,cap_adv350Common_73_6,cap_adv350Common_73_5]
  extra := asRow 0 0

private def leaf_adv350Common_74_0 : ReplayLeaf 9 6 := (decodeReplayLeaf 16 854308484317627866377375879208982170480847325447776245766408685387811634681286411261956499256325406295779687221112653018493221154326091329700182797556981919474528470017316881910265821376623711016916861328032246363615775425587875079400203481878656 (-574731831999916927701/125000000000000000000:ℚ) true)
private def leaf_adv350Common_74_1 : ReplayLeaf 9 6 := (decodeReplayLeaf 16 1065979861947888079450685407287473087667875217730734687658166787141911467820617971311682065697193219823993283597067148692149604269255819124308401618272593902451089735406281325040104615319415463973691768841917036431969639576364785874950463710748801 (-2207523985616968038339/500000000000000000000:ℚ) true)
private def leaf_adv350Common_74_2 : ReplayLeaf 9 6 := (decodeReplayLeaf 16 2282298912429278560304519691149754311759073859030843498556242647893434966110958644117040818419546673505976235772618856682570594229339805710989760472480574581166010058048386337209478715412539523304910223731315309156306570387050763218562616109625603 (-285686364582072691617/62500000000000000000:ℚ) true)
private def leaf_adv350Common_74_3 : ReplayLeaf 9 6 := (decodeReplayLeaf 16 1301025599515569238311170212586565125197527171049973280064996277233893522734183974106189505044286369190149847749372210921160770144605422551791076280096374629820974569953924407534156879893020334878463882698554366329494636085254763967938191741886725 (-2300140101501692490603/500000000000000000000:ℚ) true)

private def tree_adv350Common_74 : ChartTree 9 6 :=
  .split 0 false
    (.split 1 true
      (.split 0 true
        (.leaf leaf_adv350Common_74_0)
        (.leaf leaf_adv350Common_74_1))
      (.leaf leaf_adv350Common_74_2))
    (.leaf leaf_adv350Common_74_3)

private theorem support_adv350Common_74 : ∀ j, ((model_adv350Common_74.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_74_0_valid : leaf_adv350Common_74_0.Valid model_adv350Common_74 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_74) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 0 true false) leaf_adv350Common_74_0 (by decide +kernel)
private theorem leaf_adv350Common_74_1_valid : leaf_adv350Common_74_1.Valid model_adv350Common_74 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_74) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 0 true true) leaf_adv350Common_74_1 (by decide +kernel)
private theorem leaf_adv350Common_74_2_valid : leaf_adv350Common_74_2.Valid model_adv350Common_74 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_74) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true) leaf_adv350Common_74_2 (by decide +kernel)
private theorem leaf_adv350Common_74_3_valid : leaf_adv350Common_74_3.Valid model_adv350Common_74 ((tailRatioRanges (1:ℚ)).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_74) (R:=(tailRatioRanges (1:ℚ)).bisect 0 false true) leaf_adv350Common_74_3 (by decide +kernel)

private theorem valid_adv350Common_74 : tree_adv350Common_74.Valid model_adv350Common_74 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350Common_74_0_valid,leaf_adv350Common_74_1_valid⟩,leaf_adv350Common_74_2_valid⟩,leaf_adv350Common_74_3_valid⟩

theorem middlePrimal_replay_adv350Common_74 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_74.orders model_adv350Common_74.signs := by
    simpa only [model_adv350Common_74,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_74.orders model_adv350Common_74.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_74.orders model_adv350Common_74.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_74.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_73_0_valid
    · exact cap_adv350Common_74_1_valid
    · exact cap_adv350Common_73_2_valid
    · exact cap_adv350Common_73_1_valid
    · exact cap_adv350Common_73_6_valid
    · exact cap_adv350Common_73_5_valid
  have hExtra : model_adv350Common_74.extra.eval (chartPoint p X)≤model_adv350Common_74.extra.bound := by
    simp only [model_adv350Common_74,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_74.signs i (model_adv350Common_74.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_74 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_74,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_74 valid_adv350Common_74
private def cap_adv350Common_75_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_75_8_valid : cap_adv350Common_75_8.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_75_8) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_75 : ChartReplay 64 62 9 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 374427286555656978861704949427847119071297759268120718872311892667405020997291417919616186790361509453896973783556767003847926794896467713671703292121707903452979646903871073462362499447151738895012862226659397274416520230323479316221340827598680076865727906126546782159950535762224915221858829819150127240040271045665510973427204857974584924859734086201585689621235929019843207359006043503027321732315506926538581448625243073858749716850166924136039012264553642041699407775295250135901370630431826175809918489708466536943480739052450081229237213674254516629659231123311330607188570443991917206388970599189022369040464640484271792528860598235617074287477817613744952274738091259868013674163601057250997816345311725944288179854807722222187780691818385641206361475294870603422960303705239224448720715933365907110142649013244566106675941526814119047194114418256946655067479930720633855141249453505602223653041021718453850302092982881754872798474782562664656259452688405393934150001525796441938051742941543631948223592876458946353445500714951425704600181497222772769962249425976423126599180958191327339222026655851613967416253483309390210539651765822478123378045850234331874782663559311364150128634988918949853265227918239815827003746275442275750743683175457836662033931276278032362225261683374686612260706789202118629778181498844518381327245009147100907095364732426068917985421190092526241985265645534881751901461800487085631523581991506242475153733250763821504555280270587122327915463921964433874699467138516324074393423775627799033135967002415096026113878779140325361026034994425112155188809679531061264086 j.val
  caps := ![cap_adv350Common_74_1,cap_adv350Common_73_0,cap_adv350Common_73_1,cap_adv350Common_73_2,cap_adv350Common_73_6,cap_adv350Common_73_3,cap_adv350Common_73_4,cap_adv350Common_73_5,cap_adv350Common_75_8]
  extra := asRow 0 0

private def leaf_adv350Common_75_0 : ReplayLeaf 62 9 := (decodeReplayLeaf 16 1935154423255728010755250281686814422680063121171157276680201318915890212848415090810751803470537170790985703823093933430967202644005994559934622094168523352174349342379598887558723826350383316952688707283444739665135370478745970669059974997573888 (-1151615919154652541/250000000000000000:ℚ) true)
private def leaf_adv350Common_75_1 : ReplayLeaf 62 9 := (decodeReplayLeaf 16 1917007317788920395245870063768221048492878470112202672155428712588180507144970657231045435394453920888533619025223389676364981625103648472451347314782264290768764836633319939011644643543505237919814003459215686824731049886015878454996668128751872 (-562874922833668592757/125000000000000000000:ℚ) true)
private def leaf_adv350Common_75_2 : ReplayLeaf 62 9 := (decodeReplayLeaf 16 3347032245663608512372768628228875647460607687665311056063387896996766084067959741719998289315405790087548247944315132914644088281675499633283207444186894455427252830126491687396581012933125209545678227651544611346471720085184602533356011607814274 (-563255673236216631/125000000000000000:ℚ) true)
private def leaf_adv350Common_75_3 : ReplayLeaf 62 9 := (decodeReplayLeaf 16 2116562235974421287605389931520703357338366950300829457875153669522439952741326761924144427083322030174349252754687828248368695151541929604661541948324684151667412328314912486013378217892652700911942847144710211188574638231516451580239594615890176 (-2298255308021784801/500000000000000000:ℚ) true)
private def leaf_adv350Common_75_4 : ReplayLeaf 62 9 := (decodeReplayLeaf 16 1954872262872381096525943514367793425216307914881253605162458977372405835657539351973249988516502815870935371778274493629301662233926935667584559962664152865144259259024778497939772374464623515056921629800629994276647752113928116110596710807965826 (-2293761509651420889/500000000000000000:ℚ) true)
private def leaf_adv350Common_75_5 : ReplayLeaf 62 9 := (decodeReplayLeaf 16 2178100116969694861301885330294527638047092346494967518229359192186997400237054835922219218362802769446925859779230402799924976523806530544492757337581511012113098017229668931308309368312254272041084504456799404118165747300844353412752700632326273 (-11295394968421257/2500000000000000:ℚ) true)
private def leaf_adv350Common_75_6 : ReplayLeaf 62 9 := (decodeReplayLeaf 16 2801475126480158288914143798794020050068104515441402625659880583536093890438533471737444764583199035099874859540405962863419481518069873667302178937323874279247060642080135945385163434329556227035866862382489539621608227148945249682198741222785541 (-457281762376426143/100000000000000000:ℚ) true)
private def leaf_adv350Common_75_7 : ReplayLeaf 62 9 := (decodeReplayLeaf 16 3509476121147466178366875256224809035642586076672649602093526504509032598803174790721175306695705116566402631589650870863071175055373247418315978305115894875766662671565790744863791799648758271149808510835877661602101659421281903914308579853738114 (-141765078797137611/31250000000000000:ℚ) true)
private def leaf_adv350Common_75_8 : ReplayLeaf 62 9 := (decodeReplayLeaf 16 2750246152079705031706081637394160868171861012761941993573273205735808358973051556821069716445712884604202943818523149506919635739724440412465518293697158105458104110189710114817798199495501028257924516349852817164075857879722016172455104281354504 (-112104050412847444527/25000000000000000000:ℚ) true)
private def leaf_adv350Common_75_9 : ReplayLeaf 62 9 := (decodeReplayLeaf 16 2609464910343871344214984279999141110325044393718874333305695860504667961504480574874455421606807459228310753308006657330085327529636999753441962665473947745171549768790681357232673283715132041364255550617478162554491131364700825567535320014094853 (-2304977294507870763/500000000000000000:ℚ) true)
private def leaf_adv350Common_75_10 : ReplayLeaf 62 9 := (decodeReplayLeaf 16 2418087816968601106109478318934568410657875770995361182591872185277129418235207117725032288957059247342401773284705609668799199438906719420532484320494647906959120867246311633347668666754028015559540203679428816319510525529033561492333522125193349 (-228909927795569360091/50000000000000000000:ℚ) true)
private def leaf_adv350Common_75_11 : ReplayLeaf 62 9 := (decodeReplayLeaf 16 1528242801622804086881929544967610243369320267181258000329195533339284785664332643400803279932837185479962153057959336006926184844693011105093006896658106849323122663756050895897415619616741369164563231032128133526789046012658641171179323879170178 (-71339694470793575121/15625000000000000000:ℚ) true)

private def tree_adv350Common_75 : ChartTree 62 9 :=
  .split 1 false
    (.split 2 false
      (.split 0 true
        (.split 1 true
          (.leaf leaf_adv350Common_75_0)
          (.leaf leaf_adv350Common_75_1))
        (.leaf leaf_adv350Common_75_2))
      (.split 0 true
        (.split 2 true
          (.leaf leaf_adv350Common_75_3)
          (.leaf leaf_adv350Common_75_4))
        (.leaf leaf_adv350Common_75_5)))
    (.split 2 false
      (.split 1 true
        (.leaf leaf_adv350Common_75_6)
        (.split 2 true
          (.leaf leaf_adv350Common_75_7)
          (.leaf leaf_adv350Common_75_8)))
      (.split 1 true
        (.leaf leaf_adv350Common_75_9)
        (.split 2 true
          (.leaf leaf_adv350Common_75_10)
          (.leaf leaf_adv350Common_75_11))))

private theorem support_adv350Common_75 : ∀ j, ((model_adv350Common_75.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_75_0_valid : leaf_adv350Common_75_0.Valid model_adv350Common_75 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_75) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false) leaf_adv350Common_75_0 (by decide +kernel)
private theorem leaf_adv350Common_75_1_valid : leaf_adv350Common_75_1.Valid model_adv350Common_75 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_75) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) leaf_adv350Common_75_1 (by decide +kernel)
private theorem leaf_adv350Common_75_2_valid : leaf_adv350Common_75_2.Valid model_adv350Common_75 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_75) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_adv350Common_75_2 (by decide +kernel)
private theorem leaf_adv350Common_75_3_valid : leaf_adv350Common_75_3.Valid model_adv350Common_75 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_75) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 true false).bisect 2 true false) leaf_adv350Common_75_3 (by decide +kernel)
private theorem leaf_adv350Common_75_4_valid : leaf_adv350Common_75_4.Valid model_adv350Common_75 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_75) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 true false).bisect 2 true true) leaf_adv350Common_75_4 (by decide +kernel)
private theorem leaf_adv350Common_75_5_valid : leaf_adv350Common_75_5.Valid model_adv350Common_75 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_75) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 true true) leaf_adv350Common_75_5 (by decide +kernel)
private theorem leaf_adv350Common_75_6_valid : leaf_adv350Common_75_6.Valid model_adv350Common_75 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_75) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) leaf_adv350Common_75_6 (by decide +kernel)
private theorem leaf_adv350Common_75_7_valid : leaf_adv350Common_75_7.Valid model_adv350Common_75 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_75) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) leaf_adv350Common_75_7 (by decide +kernel)
private theorem leaf_adv350Common_75_8_valid : leaf_adv350Common_75_8.Valid model_adv350Common_75 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_75) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) leaf_adv350Common_75_8 (by decide +kernel)
private theorem leaf_adv350Common_75_9_valid : leaf_adv350Common_75_9.Valid model_adv350Common_75 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_75) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false) leaf_adv350Common_75_9 (by decide +kernel)
private theorem leaf_adv350Common_75_10_valid : leaf_adv350Common_75_10.Valid model_adv350Common_75 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_75) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false) leaf_adv350Common_75_10 (by decide +kernel)
private theorem leaf_adv350Common_75_11_valid : leaf_adv350Common_75_11.Valid model_adv350Common_75 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_75) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true) leaf_adv350Common_75_11 (by decide +kernel)

private theorem valid_adv350Common_75 : tree_adv350Common_75.Valid model_adv350Common_75 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_75_0_valid,leaf_adv350Common_75_1_valid⟩,leaf_adv350Common_75_2_valid⟩,⟨⟨leaf_adv350Common_75_3_valid,leaf_adv350Common_75_4_valid⟩,leaf_adv350Common_75_5_valid⟩⟩,⟨⟨leaf_adv350Common_75_6_valid,⟨leaf_adv350Common_75_7_valid,leaf_adv350Common_75_8_valid⟩⟩,⟨leaf_adv350Common_75_9_valid,⟨leaf_adv350Common_75_10_valid,leaf_adv350Common_75_11_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350Common_75 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_75.orders model_adv350Common_75.signs := by
    simpa only [model_adv350Common_75,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_75.orders model_adv350Common_75.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_75.orders model_adv350Common_75.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_75.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_74_1_valid
    · exact cap_adv350Common_73_0_valid
    · exact cap_adv350Common_73_1_valid
    · exact cap_adv350Common_73_2_valid
    · exact cap_adv350Common_73_6_valid
    · exact cap_adv350Common_73_3_valid
    · exact cap_adv350Common_73_4_valid
    · exact cap_adv350Common_73_5_valid
    · exact cap_adv350Common_75_8_valid
  have hExtra : model_adv350Common_75.extra.eval (chartPoint p X)≤model_adv350Common_75.extra.bound := by
    simp only [model_adv350Common_75,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_75.signs i (model_adv350Common_75.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_75 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_75,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_75 valid_adv350Common_75

private def model_adv350Common_76 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 172467129298172930011909349741539141611962111374975813132000128458158205532812 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_76_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3143201801833131824746376551915914985869026380316798713327596785281568673553867796133105698753830834368903027954707872752056703879379609283504774014653766725917198356905532046305472843663586279825372302687267932635992575728552495806870166315180032 (-144451664080533117423/31250000000000000000:ℚ) true)

private def tree_adv350Common_76 : ChartTree 3 0 :=
  .leaf leaf_adv350Common_76_0

private theorem support_adv350Common_76 : ∀ j, ((model_adv350Common_76.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_76_0_valid : leaf_adv350Common_76_0.Valid model_adv350Common_76 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_76) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_76_0 (by decide +kernel)

private theorem valid_adv350Common_76 : tree_adv350Common_76.Valid model_adv350Common_76 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_76_0_valid

theorem middlePrimal_replay_adv350Common_76 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_76.orders model_adv350Common_76.signs := by
    simpa only [model_adv350Common_76,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_76.orders model_adv350Common_76.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_76.orders model_adv350Common_76.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_76.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_76.extra.eval (chartPoint p X)≤model_adv350Common_76.extra.bound := by
    simp only [model_adv350Common_76,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_76.signs i (model_adv350Common_76.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_76 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_76,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_76 valid_adv350Common_76
private def model_adv350Common_77 : ChartReplay 64 33 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 37001186454862016451278895323507801626934464637785410402148278508069208440509804989361221585008799579405227981325178387919657250758033006630248073743013651471024321923119495403341907374350130349220505348064861178035394772388168287160742662284406903875862877320853181615859066535905649094894426445888142736971494065553835296834699841767857285551196835721560433791741801741835035862704066606370473595348245725069917769508056402953206484004035730536221906285307624971533857694026472520844675059511438473770119336147839022954911445410390588155124463004397722459567942127669131301984493722068445737294734963377042552419154075978529065531044678694685331679593395424358054471289677685202368855549527644080717712666429313015099615019311714604074711848509191434630491951855519724800414102558008791626718534608544787920075568541748903165691083628879053595458774905 j.val
  caps := ![cap_adv350Common_73_1,cap_adv350Common_73_0,cap_adv350Common_74_1,cap_adv350Common_73_3,cap_adv350Common_73_6,cap_adv350Common_75_8,cap_adv350Common_73_4]
  extra := asRow 0 0

private def leaf_adv350Common_77_0 : ReplayLeaf 33 7 := (decodeReplayLeaf 16 757756859535302367075317157027483958410136543774444402792033305655244780833583001437570098349502518819755025832135742332903395806187220498433174040480564462350480156145365066906996167025212819905767046767904513293492370068899562512958853718573312 (-1149986591499260802429/250000000000000000000:ℚ) true)
private def leaf_adv350Common_77_1 : ReplayLeaf 33 7 := (decodeReplayLeaf 16 2596737624311357554627767869208880857925804597071961033108987926671425825962365319885582037581572450865699080258739907144160383638344844362029241193521165018703832632938701166976189128440274868231894543599527245044888974913601049190906888391586048 (-2307389792716024702359/500000000000000000000:ℚ) true)
private def leaf_adv350Common_77_2 : ReplayLeaf 33 7 := (decodeReplayLeaf 16 1910974379636909187474870005035475734934758907151632112522545272058880818551337684728210550329719695639607793922637655278277911770568552849431643581577675545291473816836254161734921755770610062672133244172669275753624633565100944757936869713477888 (-144443598683444009691/31250000000000000000:ℚ) true)
private def leaf_adv350Common_77_3 : ReplayLeaf 33 7 := (decodeReplayLeaf 16 2559042374985826874185270799470496735800746426661075792860410630087069589763728654692517951054171162302867044962439568212802905300404194926604075490328463302376175225771313072277651868085077184954073908222346854963187620605054070123709381930377472 (-565709309718876781539/125000000000000000000:ℚ) true)
private def leaf_adv350Common_77_4 : ReplayLeaf 33 7 := (decodeReplayLeaf 16 2489471958963551063614645132607085933745869970847245470255244616928330696453322631774657504048057436087033932708722214312777750562295840968429345478885233617601995844689504457818357554970359577156295887037057028107402132698288568727507499271405698 (-228287891504517044667/50000000000000000000:ℚ) true)
private def leaf_adv350Common_77_5 : ReplayLeaf 33 7 := (decodeReplayLeaf 16 1850060869633708149686443542039203401046513602215432829209216259835327521707995177330672445978297902942088777331750149507257510023638832767815541554292659191441338212457865179461079958731074985058756249353779852384040839197250237408936867524362502 (-1156728356521937611839/250000000000000000000:ℚ) true)

private def tree_adv350Common_77 : ChartTree 33 7 :=
  .split 0 false
    (.split 1 true
      (.split 2 true
        (.split 1 false
          (.leaf leaf_adv350Common_77_0)
          (.leaf leaf_adv350Common_77_1))
        (.leaf leaf_adv350Common_77_2))
      (.leaf leaf_adv350Common_77_3))
    (.split 0 true
      (.leaf leaf_adv350Common_77_4)
      (.leaf leaf_adv350Common_77_5))

private theorem support_adv350Common_77 : ∀ j, ((model_adv350Common_77.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_77_0_valid : leaf_adv350Common_77_0.Valid model_adv350Common_77 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_77) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false) leaf_adv350Common_77_0 (by decide +kernel)
private theorem leaf_adv350Common_77_1_valid : leaf_adv350Common_77_1.Valid model_adv350Common_77 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_77) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv350Common_77_1 (by decide +kernel)
private theorem leaf_adv350Common_77_2_valid : leaf_adv350Common_77_2.Valid model_adv350Common_77 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_77) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_adv350Common_77_2 (by decide +kernel)
private theorem leaf_adv350Common_77_3_valid : leaf_adv350Common_77_3.Valid model_adv350Common_77 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_77) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true) leaf_adv350Common_77_3 (by decide +kernel)
private theorem leaf_adv350Common_77_4_valid : leaf_adv350Common_77_4.Valid model_adv350Common_77 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_77) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true false) leaf_adv350Common_77_4 (by decide +kernel)
private theorem leaf_adv350Common_77_5_valid : leaf_adv350Common_77_5.Valid model_adv350Common_77 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_77) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true) leaf_adv350Common_77_5 (by decide +kernel)

private theorem valid_adv350Common_77 : tree_adv350Common_77.Valid model_adv350Common_77 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_77_0_valid,leaf_adv350Common_77_1_valid⟩,leaf_adv350Common_77_2_valid⟩,leaf_adv350Common_77_3_valid⟩,⟨leaf_adv350Common_77_4_valid,leaf_adv350Common_77_5_valid⟩⟩

theorem middlePrimal_replay_adv350Common_77 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_77.orders model_adv350Common_77.signs := by
    simpa only [model_adv350Common_77,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_77.orders model_adv350Common_77.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_77.orders model_adv350Common_77.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_77.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_73_1_valid
    · exact cap_adv350Common_73_0_valid
    · exact cap_adv350Common_74_1_valid
    · exact cap_adv350Common_73_3_valid
    · exact cap_adv350Common_73_6_valid
    · exact cap_adv350Common_75_8_valid
    · exact cap_adv350Common_73_4_valid
  have hExtra : model_adv350Common_77.extra.eval (chartPoint p X)≤model_adv350Common_77.extra.bound := by
    simp only [model_adv350Common_77,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_77.signs i (model_adv350Common_77.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_77 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_77,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_77 valid_adv350Common_77

private def model_adv350Common_78 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 36451689827983493876050107850251375305223139050662403908775238529546867108139 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_78_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3140831478983830531720433085016534840971879861735234261091947348474684086724894071717444045442844590261368855122115775332257169191344556762699916798639481014873212505723245295990216570136631237573674143467233261691217232502062896560358137335451648 (-1155634264660869302031/250000000000000000000:ℚ) true)

private def tree_adv350Common_78 : ChartTree 3 0 :=
  .leaf leaf_adv350Common_78_0

private theorem support_adv350Common_78 : ∀ j, ((model_adv350Common_78.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_78_0_valid : leaf_adv350Common_78_0.Valid model_adv350Common_78 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_78) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_78_0 (by decide +kernel)

private theorem valid_adv350Common_78 : tree_adv350Common_78.Valid model_adv350Common_78 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_78_0_valid

theorem middlePrimal_replay_adv350Common_78 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_78.orders model_adv350Common_78.signs := by
    simpa only [model_adv350Common_78,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_78.orders model_adv350Common_78.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_78.orders model_adv350Common_78.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_78.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_78.extra.eval (chartPoint p X)≤model_adv350Common_78.extra.bound := by
    simp only [model_adv350Common_78,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_78.signs i (model_adv350Common_78.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_78 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_78,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_78 valid_adv350Common_78
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (7/2 : ℝ)≤p) (hb : p≤(15/4 : ℝ))
    (i : Fin 6) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 6 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]]]
    let S : Fin 6 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,true],![true,false,false]],![![true,true,true],![true,false,true],![false,false,false]],![![true,true,true],![true,false,true],![true,false,true]],![![true,true,true],![true,false,true],![false,false,true]],![![true,true,true],![true,false,true],![true,false,false]],![![true,true,true],![true,false,true],![false,false,false]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350Common_73 p ha hb X h
  · exact middlePrimal_replay_adv350Common_74 p ha hb X h
  · exact middlePrimal_replay_adv350Common_75 p ha hb X h
  · exact middlePrimal_replay_adv350Common_76 p ha hb X h
  · exact middlePrimal_replay_adv350Common_77 p ha hb X h
  · exact middlePrimal_replay_adv350Common_78 p ha hb X h

#print axioms solution
