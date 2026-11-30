-- Prove2me | solution 1 for Hlawka350.advCommonp23
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:32:45.849152+00:00
-- url     : https://prove2.me/submissions/59436bcb-b1de-4aa6-b6ae-a1b9a097756e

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
private def cap_adv350Common_59_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_59_0_valid : cap_adv350Common_59_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_59_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_59_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_59_1_valid : cap_adv350Common_59_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_59_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_59_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_59_2_valid : cap_adv350Common_59_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_59_2) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_59_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_59_3_valid : cap_adv350Common_59_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_59_3) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_59_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_59_4_valid : cap_adv350Common_59_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_59_4) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_59_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_59_5_valid : cap_adv350Common_59_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_59_5) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_59_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_59_6_valid : cap_adv350Common_59_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_59_6) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_59 : ChartReplay 64 55 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 332997787495904355898786433606500308478257767581354646348569247778711348688701321100329934166536164962216030356834379509076504972963057416906189062763615776357739668607071850139194275472220912201628666171348398620798436963760770011757774109114152877005958906535992216090477011017119445461156944809406082156220397972661287248451015949573898293781287535017307712819320108459153347803424055075247889012869871490925294198298392593648873746101532267913750410170401891070332516159962214733263423084009500519174396453893839183832448237149719605963295576483183708069967933410758341933500575455943891052954890486176603789822837734312732000067753178736473862987759132576482721551574843262644734298732465397443046180637939148419855578600665580308254110208119746958295263277165136191288874538019264348952201355047211141843845086414232415489810786554630301964329307248276404156087469652300255007898646528028510441371538526173318907905249549235670664032031496108980226556168876038566644253295221901182123583851143504457160882283921515102039397047806784023653382907525423661749385522886670903106780820656949708825271848624166750919929358008704544722593126044514037187219328542721485695906051424692180916904145119617396192077315625276944155360477645376970855165739911302112018872160751578324810984248950936897190983902205660221289334783382025450116278613425715005505015594194448692641886920679728889624130473180363246296900327626550803475 j.val
  caps := ![cap_adv350Common_59_0,cap_adv350Common_59_1,cap_adv350Common_59_2,cap_adv350Common_59_3,cap_adv350Common_59_4,cap_adv350Common_59_5,cap_adv350Common_59_6]
  extra := asRow 0 0

private def leaf_adv350Common_59_0 : ReplayLeaf 55 7 := (decodeReplayLeaf 16 162644802231091327751597806463454550429176310161592895359103764922228091585442315090910844880393217060644939681658530218947952660102681297392530511016706003264689243628702149987446964149456902415660376195840415609030828844558704323865005445460224 (-1131052423229720709249/250000000000000000000:ℚ) true)
private def leaf_adv350Common_59_1 : ReplayLeaf 55 7 := (decodeReplayLeaf 16 1819922876978316878462708529455777180764931597079611397046826866664522553582724677532066997953461552874423872808796825053420033787551093028578358554886535144491141369364536155048187225998473110191855214951586318291334690906893332506030711055155456 (-1157887168647428268039/250000000000000000000:ℚ) true)
private def leaf_adv350Common_59_2 : ReplayLeaf 55 7 := (decodeReplayLeaf 16 2975319535452906431379221781445134241666609372622113953375786136030215442483266076292122504514760437551871835042340217742577406971638126850801770163596535547556810080694042348366907657468518607165497501610579340329990544739337376994863180610171010 (-1143336129404046756579/250000000000000000000:ℚ) true)
private def leaf_adv350Common_59_3 : ReplayLeaf 55 7 := (decodeReplayLeaf 15 32535926037649201547826987949902608889085809449165465691051456104816939342573308942927893066295810762958675384709452971189240935455475704703641953529517017873410078934503657600781565308609761731477403770494071934243668043317346562 (-1159854568159334178357/250000000000000000000:ℚ) true)
private def leaf_adv350Common_59_4 : ReplayLeaf 55 7 := (decodeReplayLeaf 16 1519527133726540661441607744796418916600443732679722100396481864652488107146872264775552107591060783416443602911131752107325539874750061175451216481268048155237182336999765502439962180925375200834855000940233139387292471799441825619821081968042114 (-285987230070164455527/62500000000000000000:ℚ) true)
private def leaf_adv350Common_59_5 : ReplayLeaf 55 7 := (decodeReplayLeaf 16 895391111021993268157453177611786727489922143554376791428552984410339078755203411141934592172722325331732616839410547612810841959987794809824485479058006196726646177539072821831015674549269498686901920819900771070130421222075781191352257439928450 (-1133626464732304635057/250000000000000000000:ℚ) true)
private def leaf_adv350Common_59_6 : ReplayLeaf 55 7 := (decodeReplayLeaf 16 1089393136000788445741587108934027612864704604785642637136257760374523876692055328048338433933351601398636903535903674783826356120566876316727251403901575592270160615713944117541131015609103682543728889347853472622435024273204487252701303198486790 (-17938793429664747897/3906250000000000000:ℚ) true)
private def leaf_adv350Common_59_7 : ReplayLeaf 55 7 := (decodeReplayLeaf 16 2805366277558782721103814959341832542657680520813485764377775420299028441180144066696311000105454074555962639367055391358970289165668551312050556829332692321401431015453457873008062208626644235477752446940653844305781901579118953496425664526041218 (-1110506204511024490269/250000000000000000000:ℚ) true)
private def leaf_adv350Common_59_8 : ReplayLeaf 55 7 := (decodeReplayLeaf 16 687883543748027046398160244484866681052152818645815148518743565575552870633356109439411427655663459516691223386679832837553422478962391003724509807472575403598177635015044304135308463455072245512714426566852641857139753933188316981318580947341442 (-2287801566947905944093/500000000000000000000:ℚ) true)
private def leaf_adv350Common_59_9 : ReplayLeaf 55 7 := (decodeReplayLeaf 16 736292573169725016260253864307134670342467978932928680326465092136796403198181198219748195058770094290014048319120395981117542272366965984235293990105539350233393226774186871018760238019464489137857202277257067694368618305754892750308504593907842 (-577484825378901175869/125000000000000000000:ℚ) true)
private def leaf_adv350Common_59_10 : ReplayLeaf 55 7 := (decodeReplayLeaf 16 739177817805446103080106210104011476397759696865640452311604172118945933573757239708947815643724572445598638915697916182484546914946155796466121663206506389919884027866949413186931037168379445459071075201076004074324637172994072106292464290676866 (-2315286955990652334141/500000000000000000000:ℚ) true)
private def leaf_adv350Common_59_11 : ReplayLeaf 55 7 := (decodeReplayLeaf 16 1923452318395338378194768961962752871657572631807597237057848142465534428527903804790993972922857496436199967184607729026425550262937048280701573560633905189637082832495325170828934023342936756635817474027176505080896275665095956764614202593239170 (-1135253576122527022401/250000000000000000000:ℚ) true)
private def leaf_adv350Common_59_12 : ReplayLeaf 55 7 := (decodeReplayLeaf 16 993338148059055689637390944276541654695717263913521398308529494354968369442396618696913397333485312954138014082413666058702078663181108090159445572255876703792168403465656069534480823024341669961188197436827475172060257663178804914503210942017666 (-22827068478593691/5000000000000000:ℚ) true)

private def tree_adv350Common_59 : ChartTree 55 7 :=
  .split 1 true
    (.split 0 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_adv350Common_59_0)
          (.leaf leaf_adv350Common_59_1))
        (.split 1 false
          (.leaf leaf_adv350Common_59_2)
          (.leaf leaf_adv350Common_59_3)))
      (.split 1 false
        (.leaf leaf_adv350Common_59_4)
        (.split 2 true
          (.split 0 false
            (.leaf leaf_adv350Common_59_5)
            (.leaf leaf_adv350Common_59_6))
          (.leaf leaf_adv350Common_59_7))))
    (.split 0 true
      (.split 1 false
        (.leaf leaf_adv350Common_59_8)
        (.split 2 true
          (.split 0 false
            (.leaf leaf_adv350Common_59_9)
            (.leaf leaf_adv350Common_59_10))
          (.leaf leaf_adv350Common_59_11)))
      (.leaf leaf_adv350Common_59_12))

private theorem support_adv350Common_59 : ∀ j, ((model_adv350Common_59.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_59_0_valid : leaf_adv350Common_59_0.Valid model_adv350Common_59 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_59) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) leaf_adv350Common_59_0 (by decide +kernel)
private theorem leaf_adv350Common_59_1_valid : leaf_adv350Common_59_1.Valid model_adv350Common_59 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_59) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_adv350Common_59_1 (by decide +kernel)
private theorem leaf_adv350Common_59_2_valid : leaf_adv350Common_59_2.Valid model_adv350Common_59 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_59) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) leaf_adv350Common_59_2 (by decide +kernel)
private theorem leaf_adv350Common_59_3_valid : leaf_adv350Common_59_3.Valid model_adv350Common_59 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_59) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_adv350Common_59_3 (by decide +kernel)
private theorem leaf_adv350Common_59_4_valid : leaf_adv350Common_59_4.Valid model_adv350Common_59 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_59) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false) leaf_adv350Common_59_4 (by decide +kernel)
private theorem leaf_adv350Common_59_5_valid : leaf_adv350Common_59_5.Valid model_adv350Common_59 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_59) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 0 false false) leaf_adv350Common_59_5 (by decide +kernel)
private theorem leaf_adv350Common_59_6_valid : leaf_adv350Common_59_6.Valid model_adv350Common_59 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_59) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 0 false true) leaf_adv350Common_59_6 (by decide +kernel)
private theorem leaf_adv350Common_59_7_valid : leaf_adv350Common_59_7.Valid model_adv350Common_59 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_59) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true true) leaf_adv350Common_59_7 (by decide +kernel)
private theorem leaf_adv350Common_59_8_valid : leaf_adv350Common_59_8.Valid model_adv350Common_59 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_59) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) leaf_adv350Common_59_8 (by decide +kernel)
private theorem leaf_adv350Common_59_9_valid : leaf_adv350Common_59_9.Valid model_adv350Common_59 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_59) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false) leaf_adv350Common_59_9 (by decide +kernel)
private theorem leaf_adv350Common_59_10_valid : leaf_adv350Common_59_10.Valid model_adv350Common_59 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_59) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true) leaf_adv350Common_59_10 (by decide +kernel)
private theorem leaf_adv350Common_59_11_valid : leaf_adv350Common_59_11.Valid model_adv350Common_59 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_59) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true true) leaf_adv350Common_59_11 (by decide +kernel)
private theorem leaf_adv350Common_59_12_valid : leaf_adv350Common_59_12.Valid model_adv350Common_59 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_59) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) leaf_adv350Common_59_12 (by decide +kernel)

private theorem valid_adv350Common_59 : tree_adv350Common_59.Valid model_adv350Common_59 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_59_0_valid,leaf_adv350Common_59_1_valid⟩,⟨leaf_adv350Common_59_2_valid,leaf_adv350Common_59_3_valid⟩⟩,⟨leaf_adv350Common_59_4_valid,⟨⟨leaf_adv350Common_59_5_valid,leaf_adv350Common_59_6_valid⟩,leaf_adv350Common_59_7_valid⟩⟩⟩,⟨⟨leaf_adv350Common_59_8_valid,⟨⟨leaf_adv350Common_59_9_valid,leaf_adv350Common_59_10_valid⟩,leaf_adv350Common_59_11_valid⟩⟩,leaf_adv350Common_59_12_valid⟩⟩

theorem middlePrimal_replay_adv350Common_59 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_59.orders model_adv350Common_59.signs := by
    simpa only [model_adv350Common_59,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_59.orders model_adv350Common_59.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_59.orders model_adv350Common_59.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_59.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_59_0_valid
    · exact cap_adv350Common_59_1_valid
    · exact cap_adv350Common_59_2_valid
    · exact cap_adv350Common_59_3_valid
    · exact cap_adv350Common_59_4_valid
    · exact cap_adv350Common_59_5_valid
    · exact cap_adv350Common_59_6_valid
  have hExtra : model_adv350Common_59.extra.eval (chartPoint p X)≤model_adv350Common_59.extra.bound := by
    simp only [model_adv350Common_59,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_59.signs i (model_adv350Common_59.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_59 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_59,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_59 valid_adv350Common_59
private def cap_adv350Common_60_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(10483721/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_60_3_valid : cap_adv350Common_60_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_60_3) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_60 : ChartReplay 64 70 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 503299170023887343227756938580870114978152799942957827508828310477009725124215163808242185251952123654595536849134614289928149952005170131748442736930357958719824455062090493797125569352311156487969396754318733914812019664949240023307719583285370503235595072823610667478407088487833966633849144196915913006407493211264789626436189612364501244738130034429430478061060597242810391432936538382437284021700282074431368534871039798386575678363276733545986699368144135057561415685406263472151254183571807989593744777043520160774551641199595966584267061078061863311656620978191152844743403801783889112529071489174475992382273590222901665495627859690637977404150328599180959519657800048082008625495462856049027627333237480047159204235355871166957177514103446224568413621966314632411441428027377941898391471656751466481388772397742736001341121628761327504302026980873288417473589091178651269241918983950907580199529585045640266389021583928504181613074665047129091272755052850146181026984864438527969121222916908833486204509954616437967337647268851302686529216096935069757823195543118525330163423438470060051495483515735670829747854885035761366308083324177338765436695510516335288584238433046895468046173258079342222067897405937203407096851496852029582263420926282775331667444520328577219819073281342471281723991150096041950235777316053501461108109723579930484222310311727544447947873895788584609839129237167593656827070573946136461827380799749618267004793628498591928213699873211233924943420710083937821605807853774603482864190748085867268754872087745489656800538854455154659276629589376899252880081070134427517126688579552337220721944931820410754019797518584210547845513024557876966626279665828325189188912265296112633474656454522447253053116787113392302391555551956614383202976014878075855401707037810073544928660124830 j.val
  caps := ![cap_adv350Common_59_0,cap_adv350Common_59_2,cap_adv350Common_59_4,cap_adv350Common_60_3,cap_adv350Common_59_5,cap_adv350Common_59_6,cap_adv350Common_59_3]
  extra := asRow 0 0

private def leaf_adv350Common_60_0 : ReplayLeaf 70 7 := (decodeReplayLeaf 16 155685296589155187843052209003896283457617567548556654914885974698861359029498380365877768729771812989586219817903069496935254397366849487676557411603552305204969447466830732968823401765272513060302477704960422935144810923297147287902278410178816 (-565671672728524249941/125000000000000000000:ℚ) true)
private def leaf_adv350Common_60_1 : ReplayLeaf 70 7 := (decodeReplayLeaf 16 1817085194039293184987917240126677989115712093109443877884905577437953762070891050397770487979507398114420578020843453749163868252518649534704468758170767307764504356863681530790737627286192869054811140800257770468802156715295522851368964644241665 (-288126053894251443993/62500000000000000000:ℚ) true)
private def leaf_adv350Common_60_2 : ReplayLeaf 70 7 := (decodeReplayLeaf 16 2818828946604904073746697177262350824689503072334430793367502064735810854825512495496314978902438257574359892324796407144313050042588437462442766833818341659339919997359975454864670221955923445796673040926971678859177104801319461857966192467837185 (-568841737241259008811/125000000000000000000:ℚ) true)
private def leaf_adv350Common_60_3 : ReplayLeaf 70 7 := (decodeReplayLeaf 16 1155714588037574495580182414702471060834410340763608701289141923655064799907885858176662764178140804797029167728674926102050857101380133360611249177641693503677907410686721639872424867388961650393905797934936309498076371475508052030967576232296705 (-1157782086161059013943/250000000000000000000:ℚ) true)
private def leaf_adv350Common_60_4 : ReplayLeaf 70 7 := (decodeReplayLeaf 16 2661906030789882744684787860445770325966526021889732681899715688536212331439805024303296779744792613743909343867101704855512357701550350927986608023173359016167216563603222685514633564409419683176612881103384020462832848401623559257356772349001858 (-91822959314672839989/20000000000000000000:ℚ) true)
private def leaf_adv350Common_60_5 : ReplayLeaf 70 7 := (decodeReplayLeaf 16 146509223133845381363003941491060622820661527656087430828013528333601350983799133963105294896183182093012763884961081109953366011870826111098763649452028026752866320325916784335460984088356998940450288161584877291933430284623840106586212602077441 (-289644326485427205903/62500000000000000000:ℚ) true)
private def leaf_adv350Common_60_6 : ReplayLeaf 70 7 := (decodeReplayLeaf 16 778735032020564318199796273982788185978876443068594121487722298164819526337423048769490654762427301035410019742623517577714169708209992378152353583024260449095146614596286605249674115101837047516800054179875669933014071772849513596648574070239362 (-578693481868465021809/125000000000000000000:ℚ) true)
private def leaf_adv350Common_60_7 : ReplayLeaf 70 7 := (decodeReplayLeaf 16 1888963758885668793788523490624279316588875666111321602645686636658677896715566150393235660306311630735953255031666238866945438014223235862973501381819928932146019465593930674279966816532206056475336058987019542154039444150003971607986755100823813 (-2299814922639494261847/500000000000000000000:ℚ) true)
private def leaf_adv350Common_60_8 : ReplayLeaf 70 7 := (decodeReplayLeaf 16 2821735471583561677303480695993548736670817609581000225647517475126817972558169765399425692914748096301193776696765156434128819596252706488756071389941764759642516237814098034071596210062041842702033716596155995715139974454465548504561967632920837 (-457384118130295455471/100000000000000000000:ℚ) true)
private def leaf_adv350Common_60_9 : ReplayLeaf 70 7 := (decodeReplayLeaf 16 1583120117607572116236838318633033712527461230138743082219713366625770266095890194549521307269295443075034272144119169953993025875066278760851747486047027063437371972122985200687868820626401311649888094126994018802469069072789130521110757781496069 (-574318683525209852691/125000000000000000000:ℚ) true)
private def leaf_adv350Common_60_10 : ReplayLeaf 70 7 := (decodeReplayLeaf 16 1234626788092588990679214227207464848985635922360959063227909681052884447715969330747984178310975916742676599772792129120353077040244794523692691480417079179109358644090585930023632149444830314710711370313610690081517898155847659370617150033391877 (-2300786414940268952049/500000000000000000000:ℚ) true)
private def leaf_adv350Common_60_11 : ReplayLeaf 70 7 := (decodeReplayLeaf 16 967368914676920986937060888196463278932413579831336890118972465151715823887517973351569906301815900602993670830012312303325788945616840249772797407210672097293005365603462188663011822771980984541265583269938998301280191593492656112655003980165249 (-1149847259485931914983/250000000000000000000:ℚ) true)
private def leaf_adv350Common_60_12 : ReplayLeaf 70 7 := (decodeReplayLeaf 16 1669975694043480577165894982113752977897298286353167763899725532768977879979791933977889943862462189236283168249270173339512140969531563314059343803219280062825670997835447130524098802399613857611984619828153038576433724467626392508606314044596353 (-577811873749895608527/125000000000000000000:ℚ) true)
private def leaf_adv350Common_60_13 : ReplayLeaf 70 7 := (decodeReplayLeaf 16 740318465024370709806683078228619213953999907789738536298177844413451744674506282685509618209940373398578956605040825373815975818558199492243059623825703906549351944332803310409736446752535082220650390923050332761428423796538122608908873067757825 (-453700131061549273971/100000000000000000000:ℚ) true)
private def leaf_adv350Common_60_14 : ReplayLeaf 70 7 := (decodeReplayLeaf 16 676923177352500936505823966463851309358984690247897273293785253770273404317212798696149968459824807054856744060203541177461373215120509895369582911371728186083071445299801158903457301051263889291808771940529305326542845586345680937924082542063746 (-2304240562190535782529/500000000000000000000:ℚ) true)
private def leaf_adv350Common_60_15 : ReplayLeaf 70 7 := (decodeReplayLeaf 16 1018515658915011926832423600305892545833548203702580729136088415569260110238261956190182204564216793685929914074153095890961791026292769270518531583795748607589508375374418527417238358632431177121697480095781053328415973878853483714179237078319366 (-72273577411003964007/15625000000000000000:ℚ) true)

private def tree_adv350Common_60 : ChartTree 70 7 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv350Common_60_0)
          (.split 2 false
            (.split 2 true
              (.leaf leaf_adv350Common_60_1)
              (.leaf leaf_adv350Common_60_2))
            (.leaf leaf_adv350Common_60_3)))
        (.split 0 false
          (.leaf leaf_adv350Common_60_4)
          (.leaf leaf_adv350Common_60_5)))
      (.split 0 false
        (.leaf leaf_adv350Common_60_6)
        (.split 1 false
          (.split 2 false
            (.split 2 true
              (.leaf leaf_adv350Common_60_7)
              (.leaf leaf_adv350Common_60_8))
            (.split 2 true
              (.leaf leaf_adv350Common_60_9)
              (.leaf leaf_adv350Common_60_10)))
          (.leaf leaf_adv350Common_60_11))))
    (.split 0 true
      (.split 0 false
        (.leaf leaf_adv350Common_60_12)
        (.split 1 false
          (.leaf leaf_adv350Common_60_13)
          (.leaf leaf_adv350Common_60_14)))
      (.leaf leaf_adv350Common_60_15))

private theorem support_adv350Common_60 : ∀ j, ((model_adv350Common_60.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_60_0_valid : leaf_adv350Common_60_0.Valid model_adv350Common_60 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_60) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_adv350Common_60_0 (by decide +kernel)
private theorem leaf_adv350Common_60_1_valid : leaf_adv350Common_60_1.Valid model_adv350Common_60 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_60) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 2 true false) leaf_adv350Common_60_1 (by decide +kernel)
private theorem leaf_adv350Common_60_2_valid : leaf_adv350Common_60_2.Valid model_adv350Common_60 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_60) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 2 true true) leaf_adv350Common_60_2 (by decide +kernel)
private theorem leaf_adv350Common_60_3_valid : leaf_adv350Common_60_3.Valid model_adv350Common_60 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_60) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true) leaf_adv350Common_60_3 (by decide +kernel)
private theorem leaf_adv350Common_60_4_valid : leaf_adv350Common_60_4.Valid model_adv350Common_60 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_60) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv350Common_60_4 (by decide +kernel)
private theorem leaf_adv350Common_60_5_valid : leaf_adv350Common_60_5.Valid model_adv350Common_60 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_60) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv350Common_60_5 (by decide +kernel)
private theorem leaf_adv350Common_60_6_valid : leaf_adv350Common_60_6.Valid model_adv350Common_60 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_60) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) leaf_adv350Common_60_6 (by decide +kernel)
private theorem leaf_adv350Common_60_7_valid : leaf_adv350Common_60_7.Valid model_adv350Common_60 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_60) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true false) leaf_adv350Common_60_7 (by decide +kernel)
private theorem leaf_adv350Common_60_8_valid : leaf_adv350Common_60_8.Valid model_adv350Common_60 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_60) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true true) leaf_adv350Common_60_8 (by decide +kernel)
private theorem leaf_adv350Common_60_9_valid : leaf_adv350Common_60_9.Valid model_adv350Common_60 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_60) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true false) leaf_adv350Common_60_9 (by decide +kernel)
private theorem leaf_adv350Common_60_10_valid : leaf_adv350Common_60_10.Valid model_adv350Common_60 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_60) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true true) leaf_adv350Common_60_10 (by decide +kernel)
private theorem leaf_adv350Common_60_11_valid : leaf_adv350Common_60_11.Valid model_adv350Common_60 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_60) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true) leaf_adv350Common_60_11 (by decide +kernel)
private theorem leaf_adv350Common_60_12_valid : leaf_adv350Common_60_12.Valid model_adv350Common_60 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_60) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false false) leaf_adv350Common_60_12 (by decide +kernel)
private theorem leaf_adv350Common_60_13_valid : leaf_adv350Common_60_13.Valid model_adv350Common_60 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_60) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false false) leaf_adv350Common_60_13 (by decide +kernel)
private theorem leaf_adv350Common_60_14_valid : leaf_adv350Common_60_14.Valid model_adv350Common_60 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_60) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_adv350Common_60_14 (by decide +kernel)
private theorem leaf_adv350Common_60_15_valid : leaf_adv350Common_60_15.Valid model_adv350Common_60 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_60) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) leaf_adv350Common_60_15 (by decide +kernel)

private theorem valid_adv350Common_60 : tree_adv350Common_60.Valid model_adv350Common_60 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_60_0_valid,⟨⟨leaf_adv350Common_60_1_valid,leaf_adv350Common_60_2_valid⟩,leaf_adv350Common_60_3_valid⟩⟩,⟨leaf_adv350Common_60_4_valid,leaf_adv350Common_60_5_valid⟩⟩,⟨leaf_adv350Common_60_6_valid,⟨⟨⟨leaf_adv350Common_60_7_valid,leaf_adv350Common_60_8_valid⟩,⟨leaf_adv350Common_60_9_valid,leaf_adv350Common_60_10_valid⟩⟩,leaf_adv350Common_60_11_valid⟩⟩⟩,⟨⟨leaf_adv350Common_60_12_valid,⟨leaf_adv350Common_60_13_valid,leaf_adv350Common_60_14_valid⟩⟩,leaf_adv350Common_60_15_valid⟩⟩

theorem middlePrimal_replay_adv350Common_60 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_60.orders model_adv350Common_60.signs := by
    simpa only [model_adv350Common_60,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_60.orders model_adv350Common_60.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_60.orders model_adv350Common_60.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_60.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_59_0_valid
    · exact cap_adv350Common_59_2_valid
    · exact cap_adv350Common_59_4_valid
    · exact cap_adv350Common_60_3_valid
    · exact cap_adv350Common_59_5_valid
    · exact cap_adv350Common_59_6_valid
    · exact cap_adv350Common_59_3_valid
  have hExtra : model_adv350Common_60.extra.eval (chartPoint p X)≤model_adv350Common_60.extra.bound := by
    simp only [model_adv350Common_60,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_60.signs i (model_adv350Common_60.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_60 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_60,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_60 valid_adv350Common_60
private def model_adv350Common_61 : ChartReplay 64 36 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 6024250055250197161588078610371731863291887704288226135576561688752496402128840906281444384217992488505265809928845133612754076727405598158212008018492320210557370124172743848613636499405503152542586035180844368007081460436345709764471785241862831916567997586654081126582382288328706917906172203385765535557487143761978950373880324549819330736950230580870288389943004845737172423477527258775743111716712747536636124120491231153706070007997008214242154572257362003419228529772284763544240159935093707101378608299714676588538261904033274770819616209649526690327141349842460855704124809720724155618923266294441873196389630687649714241695215322028292239192833111032303253927064615016096950531134917187200409671046513205615115866895758044718245465176190853102187214203184977856769234766474301524941393891485254054435243814492429143590604909443363061876976625997012738476841549072411922080919510486470512922370446641038548370155858964406 j.val
  caps := ![cap_adv350Common_59_0,cap_adv350Common_59_1,cap_adv350Common_59_2,cap_adv350Common_59_5,cap_adv350Common_59_4,cap_adv350Common_59_6,cap_adv350Common_59_3]
  extra := asRow 0 0

private def leaf_adv350Common_61_0 : ReplayLeaf 36 7 := (decodeReplayLeaf 15 34391165667744571512178127873360908345022836682483830299087617232996474948558278816125559610271567058138755377908652441874966017922223019056844801100400502232645090808689320891464858271386826382555962255557919379287405346681975040 (-56559324952462556631/12500000000000000000:ℚ) true)
private def leaf_adv350Common_61_1 : ReplayLeaf 36 7 := (decodeReplayLeaf 16 2899884626783844509591061980957048354386408644382529131810153222665083614427675309010665561568627763386453595572061860776126424164895596461108057761309737154159142350433102304679423608158268871484671092865081443658538947216144594391400708934451330 (-1143473598168936033561/250000000000000000000:ℚ) true)
private def leaf_adv350Common_61_2 : ReplayLeaf 36 7 := (decodeReplayLeaf 16 3608423360349460779035342119614229994336391793908492260987653757093580146428280286034335243118699699226398300230901103022767762639160974260135204766697379542082843557624254557980088281743312381221490160307215404474572546181143593958444003521478786 (-284302988750251071/62500000000000000:ℚ) true)
private def leaf_adv350Common_61_3 : ReplayLeaf 36 7 := (decodeReplayLeaf 15 735840389270175180599317731476591621560681619281700898428171185399789412945348532358368601410398891666313757701827612634524152174179958197582394668301210459144364667008071894910873965105727246392295196502270860371779685629030531330 (-5792852277514707/1250000000000000:ℚ) true)
private def leaf_adv350Common_61_4 : ReplayLeaf 36 7 := (decodeReplayLeaf 16 526851724508057186632719622364323999226792486892363792384409855571518441766429380501983304921752872282008330558499821088516935773877714533532139692286230520537922178505534987162363141816184578044503723816320699411172893292685853435752265798574210 (-1141713139685945161203/250000000000000000000:ℚ) true)
private def leaf_adv350Common_61_5 : ReplayLeaf 36 7 := (decodeReplayLeaf 16 1411431456863428632552160591501916521071979084156392216202990635189327636699925595395131993022443418062022898965650207910821880898307801552524344514803219430350891142466711256853527302898231829850997670074453225890776403389746201789450484924330114 (-1158775163936734464231/250000000000000000000:ℚ) true)
private def leaf_adv350Common_61_6 : ReplayLeaf 36 7 := (decodeReplayLeaf 16 1726416138474131545864370041581305672380988852398142814900194626322714217554433895877517332090695299374836336012984960435669259731691603704899927240576072250445313825280556576045963756036158458493425463889074019111081000731984903337134070797635714 (-563982249989860055217/125000000000000000000:ℚ) true)
private def leaf_adv350Common_61_7 : ReplayLeaf 36 7 := (decodeReplayLeaf 16 2453973351548890125932254343428372153866104155847002316428770897978523794310465317354133547972914040742589702476549513613090520385215584918624886796336528756347920354559717857700820627046161703675655709170158496266510479199283734785919324703522946 (-1145859764160952579089/250000000000000000000:ℚ) true)
private def leaf_adv350Common_61_8 : ReplayLeaf 36 7 := (decodeReplayLeaf 16 1476058790436429400253928554751762049783569955322899945820553070201936748859413914445357457643452697069762014349512023717918375211854814720468329116134446145724722379195389012262152748730304108168209318599270188796095763068502171450619113718210690 (-1123429006432889467359/250000000000000000000:ℚ) true)

private def tree_adv350Common_61 : ChartTree 36 7 :=
  .split 0 true
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv350Common_61_0)
          (.leaf leaf_adv350Common_61_1))
        (.split 0 false
          (.leaf leaf_adv350Common_61_2)
          (.leaf leaf_adv350Common_61_3)))
      (.split 1 false
        (.leaf leaf_adv350Common_61_4)
        (.leaf leaf_adv350Common_61_5)))
    (.split 1 true
      (.split 0 false
        (.leaf leaf_adv350Common_61_6)
        (.leaf leaf_adv350Common_61_7))
      (.leaf leaf_adv350Common_61_8))

private theorem support_adv350Common_61 : ∀ j, ((model_adv350Common_61.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_61_0_valid : leaf_adv350Common_61_0.Valid model_adv350Common_61 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_61) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_adv350Common_61_0 (by decide +kernel)
private theorem leaf_adv350Common_61_1_valid : leaf_adv350Common_61_1.Valid model_adv350Common_61 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_61) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_adv350Common_61_1 (by decide +kernel)
private theorem leaf_adv350Common_61_2_valid : leaf_adv350Common_61_2.Valid model_adv350Common_61 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_61) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) leaf_adv350Common_61_2 (by decide +kernel)
private theorem leaf_adv350Common_61_3_valid : leaf_adv350Common_61_3.Valid model_adv350Common_61 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_61) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) leaf_adv350Common_61_3 (by decide +kernel)
private theorem leaf_adv350Common_61_4_valid : leaf_adv350Common_61_4.Valid model_adv350Common_61 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_61) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false) leaf_adv350Common_61_4 (by decide +kernel)
private theorem leaf_adv350Common_61_5_valid : leaf_adv350Common_61_5.Valid model_adv350Common_61 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_61) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true) leaf_adv350Common_61_5 (by decide +kernel)
private theorem leaf_adv350Common_61_6_valid : leaf_adv350Common_61_6.Valid model_adv350Common_61 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_61) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false) leaf_adv350Common_61_6 (by decide +kernel)
private theorem leaf_adv350Common_61_7_valid : leaf_adv350Common_61_7.Valid model_adv350Common_61 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_61) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true) leaf_adv350Common_61_7 (by decide +kernel)
private theorem leaf_adv350Common_61_8_valid : leaf_adv350Common_61_8.Valid model_adv350Common_61 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_61) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true) leaf_adv350Common_61_8 (by decide +kernel)

private theorem valid_adv350Common_61 : tree_adv350Common_61.Valid model_adv350Common_61 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_61_0_valid,leaf_adv350Common_61_1_valid⟩,⟨leaf_adv350Common_61_2_valid,leaf_adv350Common_61_3_valid⟩⟩,⟨leaf_adv350Common_61_4_valid,leaf_adv350Common_61_5_valid⟩⟩,⟨⟨leaf_adv350Common_61_6_valid,leaf_adv350Common_61_7_valid⟩,leaf_adv350Common_61_8_valid⟩⟩

theorem middlePrimal_replay_adv350Common_61 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_61.orders model_adv350Common_61.signs := by
    simpa only [model_adv350Common_61,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_61.orders model_adv350Common_61.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_61.orders model_adv350Common_61.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_61.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_59_0_valid
    · exact cap_adv350Common_59_1_valid
    · exact cap_adv350Common_59_2_valid
    · exact cap_adv350Common_59_5_valid
    · exact cap_adv350Common_59_4_valid
    · exact cap_adv350Common_59_6_valid
    · exact cap_adv350Common_59_3_valid
  have hExtra : model_adv350Common_61.extra.eval (chartPoint p X)≤model_adv350Common_61.extra.bound := by
    simp only [model_adv350Common_61,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_61.signs i (model_adv350Common_61.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_61 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_61,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_61 valid_adv350Common_61

private def model_adv350Common_62 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![true,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 232199421480132262397924409096554694129528939987948101773932980738368717784491 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_62_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 11 729127911746249287494711374665437806936382289296551417961699188125774005529486224532599891136966430921606431938183401828554213443534778836565351261529960181747211669504 (-2300929190339182846119/500000000000000000000:ℚ) true)

private def tree_adv350Common_62 : ChartTree 3 0 :=
  .leaf leaf_adv350Common_62_0

private theorem support_adv350Common_62 : ∀ j, ((model_adv350Common_62.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_62_0_valid : leaf_adv350Common_62_0.Valid model_adv350Common_62 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_62) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_62_0 (by decide +kernel)

private theorem valid_adv350Common_62 : tree_adv350Common_62.Valid model_adv350Common_62 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_62_0_valid

theorem middlePrimal_replay_adv350Common_62 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![true,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_62.orders model_adv350Common_62.signs := by
    simpa only [model_adv350Common_62,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_62.orders model_adv350Common_62.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_62.orders model_adv350Common_62.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_62.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_62.extra.eval (chartPoint p X)≤model_adv350Common_62.extra.bound := by
    simp only [model_adv350Common_62,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_62.signs i (model_adv350Common_62.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_62 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_62,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_62 valid_adv350Common_62

private def model_adv350Common_63 : ChartReplay 64 6 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 92716146651654143983161291860497325692203758846021400133177807082602378794532744277774053407598881811682885295035763190096354012388821976282808141594794223 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_63_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 282396428792190191880993876624820690111475823541206902013644341105444684389978400177195730714815639026719889738648887237439861828043312554997065146234647391948739371612975791110601586726802645133992107396621683266775873575505961693596947343876096 (-57097718020015583151/12500000000000000000:ℚ) true)

private def tree_adv350Common_63 : ChartTree 6 0 :=
  .leaf leaf_adv350Common_63_0

private theorem support_adv350Common_63 : ∀ j, ((model_adv350Common_63.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_63_0_valid : leaf_adv350Common_63_0.Valid model_adv350Common_63 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_63) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_63_0 (by decide +kernel)

private theorem valid_adv350Common_63 : tree_adv350Common_63.Valid model_adv350Common_63 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_63_0_valid

theorem middlePrimal_replay_adv350Common_63 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_63.orders model_adv350Common_63.signs := by
    simpa only [model_adv350Common_63,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_63.orders model_adv350Common_63.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_63.orders model_adv350Common_63.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_63.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_63.extra.eval (chartPoint p X)≤model_adv350Common_63.extra.bound := by
    simp only [model_adv350Common_63,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_63.signs i (model_adv350Common_63.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_63 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_63,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_63 valid_adv350Common_63

private def model_adv350Common_64 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_64_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 14 39888672620910741958663379997423249527746862045728187050719719991674393106090082174550408092065458096058533672300227028275486283935601871473315232052000037812556861279953140211312424393961836186992346686831730032640 (-2279977014335468842161/500000000000000000000:ℚ) true)

private def tree_adv350Common_64 : ChartTree 0 0 :=
  .leaf leaf_adv350Common_64_0

private theorem support_adv350Common_64 : ∀ j, ((model_adv350Common_64.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_64_0_valid : leaf_adv350Common_64_0.Valid model_adv350Common_64 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_64) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_64_0 (by decide +kernel)

private theorem valid_adv350Common_64 : tree_adv350Common_64.Valid model_adv350Common_64 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_64_0_valid

theorem middlePrimal_replay_adv350Common_64 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_64.orders model_adv350Common_64.signs := by
    simpa only [model_adv350Common_64,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_64.orders model_adv350Common_64.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_64.orders model_adv350Common_64.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_64.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_64.extra.eval (chartPoint p X)≤model_adv350Common_64.extra.bound := by
    simp only [model_adv350Common_64,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_64.signs i (model_adv350Common_64.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_64 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_64,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_64 valid_adv350Common_64

private def model_adv350Common_65 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_65_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 2054870808318672592977491306027741533971832901686857514642586644456073699436967963396257538748599806291541813577203718022453542009519728568569353897831205556679704135214256955896601019716110082242273128492133476728530313920909990814544415242231808 (-246799693580371310151/62500000000000000000:ℚ) true)

private def tree_adv350Common_65 : ChartTree 0 0 :=
  .leaf leaf_adv350Common_65_0

private theorem support_adv350Common_65 : ∀ j, ((model_adv350Common_65.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_65_0_valid : leaf_adv350Common_65_0.Valid model_adv350Common_65 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_65) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_65_0 (by decide +kernel)

private theorem valid_adv350Common_65 : tree_adv350Common_65.Valid model_adv350Common_65 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_65_0_valid

theorem middlePrimal_replay_adv350Common_65 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_65.orders model_adv350Common_65.signs := by
    simpa only [model_adv350Common_65,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_65.orders model_adv350Common_65.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_65.orders model_adv350Common_65.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_65.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_65.extra.eval (chartPoint p X)≤model_adv350Common_65.extra.bound := by
    simp only [model_adv350Common_65,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_65.signs i (model_adv350Common_65.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_65 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_65,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_65 valid_adv350Common_65

private def model_adv350Common_66 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_66_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 1759582451559304940118505622870607887313024246662010991821252439981567772635069383948369514777031007690974753436800531328389073689428662363139587193690481084792869755762828691214468690955489805905686177242738915015802463040922388217458602752729088 (-979679906144649543981/250000000000000000000:ℚ) true)

private def tree_adv350Common_66 : ChartTree 0 0 :=
  .leaf leaf_adv350Common_66_0

private theorem support_adv350Common_66 : ∀ j, ((model_adv350Common_66.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_66_0_valid : leaf_adv350Common_66_0.Valid model_adv350Common_66 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_66) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_66_0 (by decide +kernel)

private theorem valid_adv350Common_66 : tree_adv350Common_66.Valid model_adv350Common_66 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_66_0_valid

theorem middlePrimal_replay_adv350Common_66 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_66.orders model_adv350Common_66.signs := by
    simpa only [model_adv350Common_66,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_66.orders model_adv350Common_66.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_66.orders model_adv350Common_66.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_66.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_66.extra.eval (chartPoint p X)≤model_adv350Common_66.extra.bound := by
    simp only [model_adv350Common_66,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_66.signs i (model_adv350Common_66.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_66 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_66,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_66 valid_adv350Common_66
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (7/2 : ℝ)≤p) (hb : p≤(15/4 : ℝ))
    (i : Fin 8) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 8 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]]]
    let S : Fin 8 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![false,true,false]],![![true,true,true],![true,true,false],![true,false,false]],![![true,true,true],![true,true,false],![false,false,false]],![![true,true,true],![true,false,true],![true,false,true]],![![true,true,true],![true,false,true],![true,false,true]],![![true,true,true],![true,false,true],![true,false,false]],![![true,true,true],![true,false,true],![false,false,true]],![![true,true,true],![true,false,true],![false,false,false]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350Common_59 p ha hb X h
  · exact middlePrimal_replay_adv350Common_60 p ha hb X h
  · exact middlePrimal_replay_adv350Common_61 p ha hb X h
  · exact middlePrimal_replay_adv350Common_62 p ha hb X h
  · exact middlePrimal_replay_adv350Common_63 p ha hb X h
  · exact middlePrimal_replay_adv350Common_64 p ha hb X h
  · exact middlePrimal_replay_adv350Common_65 p ha hb X h
  · exact middlePrimal_replay_adv350Common_66 p ha hb X h

#print axioms solution
