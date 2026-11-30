-- Prove2me | solution 1 for Hlawka350.advCommonp60
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:42:58.260615+00:00
-- url     : https://prove2.me/submissions/5d6922d7-b1fb-4d72-969d-ea248f1b55b1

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
private def cap_adv350Common_255_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_255_0_valid : cap_adv350Common_255_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_255_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_255_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_255_1_valid : cap_adv350Common_255_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_255_1) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_255_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_255_2_valid : cap_adv350Common_255_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_255_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_255_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_255_3_valid : cap_adv350Common_255_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_255_3) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_255_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_255_4_valid : cap_adv350Common_255_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_255_4) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_255_5 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3653087954713/5000000000000:ℚ),(26085389/100000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_255_5_valid : cap_adv350Common_255_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_255_5) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_255_6 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(728401203433/1250000000000:ℚ),(48539511/100000000:ℚ),(33210593/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_255_6_valid : cap_adv350Common_255_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_255_6) (p:=(7/2:ℚ)) (caps:=![⟨(456693084027/1250000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_255 : ChartReplay 64 65 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 305154392494907826313347157866093673122575179243147681014079697832651679474899392192659166658105446104672269255227720547991006163986178376685479217630196645148361883191019268557169370844655103904162090826668883497205677547950421751725501099600931826364507963794363019515468819151343943075219086425437038899350850420964565225187479597495893178165945520485035434192577399506285940755661840322871037046539180333801929047805356397340094750856392892245389052352606672953956660430016664919662789466406165586288087171589231813872537357456726758920086543323885565087201027813390290025206194074307020968088930817846933688203120217751322377744837604270224468410279532886222895267911774390669217460101304570155593777522831592911053529404747243258555999811254296653853760112377463271298399110927784013328227641529206261255375310233338402046505984974922389704291412986791770525086166271206672197600639795478249104411825255785319801448489607669596453263922244006603004973709770979482395163069727864141381595477612939045145722892542161766038412573337511140649929474334774329099297990109350100599384959792531010941780097232219442479543345779492365637173390423390034373809184037443654762674066392788773647619649413253538215068930236529813551883543533589637661357037710443748494634918228416931692064310309500077322229124363983948575108727246955380128621456325007522854567427730613178701172747281271414087044162119427375356279852676255085419937930099144163624441621661921365038265142375733472700339005461852499784923568865886975704916786697827419936735087969238860337218531293917469445323472868948579242310567757231160760634295565080012503725041919193855026799946970833652905772414947108264412125240665 j.val
  caps := ![cap_adv350Common_255_0,cap_adv350Common_255_1,cap_adv350Common_255_2,cap_adv350Common_255_3,cap_adv350Common_255_4,cap_adv350Common_255_5,cap_adv350Common_255_6]
  extra := asRow 0 0

private def leaf_adv350Common_255_0 : ReplayLeaf 65 7 := (decodeReplayLeaf 16 3799610910205090146393162487072882873710804150146997037250738111262395006583452530659470724738783195479654426298627581394001351603623774217928354909103620768415212625384490543941132325412829746352687311032077866803065664335631309037555027611197569 (-1155401301912704279499/250000000000000000000:ℚ) true)
private def leaf_adv350Common_255_1 : ReplayLeaf 65 7 := (decodeReplayLeaf 16 3125189411095412114551758113784355631681366572287635665493940282955559436981559032264422350996644802585474454145044768190823246507651034527856902033054376530311881939545625996662921471334953936647731456014206658723579129207255260259773438598074497 (-562600610237474419059/125000000000000000000:ℚ) true)
private def leaf_adv350Common_255_2 : ReplayLeaf 65 7 := (decodeReplayLeaf 16 2213017773626892280238750441630291108854258883926785283288186005947114575995483714741308702244856237562369628384428404557585945295259579524308017949674855914520396466428486914096838689732306392373263958176590402901206159906540451169499179054993537 (-226031321801742974559/50000000000000000000:ℚ) true)
private def leaf_adv350Common_255_3 : ReplayLeaf 65 7 := (decodeReplayLeaf 16 3026046298969452502097798346926038207315762281421756531291173652354502610186993803757263024639066813436692993146204938314401841651560358047542716801074121691480474127628930510164120002140206383472213100019232658994157394471024408350739532802293889 (-2236691213305846713/500000000000000000:ℚ) true)
private def leaf_adv350Common_255_4 : ReplayLeaf 65 7 := (decodeReplayLeaf 16 1936396940023273583524237711304453277431582473867735903555329658636447505021190729866741882145844191923728872780794168950718767754442161790820363956442998973929123555304828888922174944118741836611767303110092739372397955348608028831899917103558913 (-1157211931312085569341/250000000000000000000:ℚ) true)
private def leaf_adv350Common_255_5 : ReplayLeaf 65 7 := (decodeReplayLeaf 16 1452754496744416448972486486819541674024647862866167380090265790496452725236535908367061789370700512560851400024248649928284659711415554408087138271543726133014261915590089839742869155131468714767787810642430457421156330293024972658423255885672705 (-575911334708168373933/125000000000000000000:ℚ) true)
private def leaf_adv350Common_255_6 : ReplayLeaf 65 7 := (decodeReplayLeaf 16 2365153055079105413821713662971071327419382154193966023069899870424757966430252728701133769910270956064164629323716830861424517824132023792628242997459663315853877132899112097385943288832199904422004652154299513358571187084328664609717109166014723 (-569631986059171377891/125000000000000000000:ℚ) true)
private def leaf_adv350Common_255_7 : ReplayLeaf 65 7 := (decodeReplayLeaf 16 2361267035245962389894697218041518771951403605779201701975796351911476670211190169188820675784829607383129279809781494808413892491597110422354233256907700303623733740641382257978750585494354555346055099743454477827770245956513449321792401463935235 (-2276614343998620853893/500000000000000000000:ℚ) true)
private def leaf_adv350Common_255_8 : ReplayLeaf 65 7 := (decodeReplayLeaf 16 1631900055332098570204519779219045748634533327227763199347872523938380975140001065627473890761796420724446898390921625354138565579883461600245946207347136861050922858602964349931179215973013554477303852907157555490158590463248895737311162897682689 (-1158609583447212099453/250000000000000000000:ℚ) true)
private def leaf_adv350Common_255_9 : ReplayLeaf 65 7 := (decodeReplayLeaf 16 2946387463626474798624074862559193204787483616034923403658862713218153430362644391800873878992047466767104822822193497419858036636058282263158349249444596330294585333678655989654021799966994545122924041422528400010620227989065189916038128152244483 (-286715806374204593613/62500000000000000000:ℚ) true)
private def leaf_adv350Common_255_10 : ReplayLeaf 65 7 := (decodeReplayLeaf 16 1157744008648994195984202621624005521069985779662387512126856391152331081235357349895112742752915755487751531353552366097995813338188668828904193249233231250162551945797266219929479245827500515452448095180110887064242306593103189821223654636761345 (-287254948957229922681/62500000000000000000:ℚ) true)
private def leaf_adv350Common_255_11 : ReplayLeaf 65 7 := (decodeReplayLeaf 16 1575139442020944610527475166509449526333838659983684475272539401157258813391981597069941305508419484554086521602143041244110392428603887937516475372755542338661630192162255303053521980791502809088040507952319580211147183048448122024255190263886081 (-460702159972829134983/100000000000000000000:ℚ) true)
private def leaf_adv350Common_255_12 : ReplayLeaf 65 7 := (decodeReplayLeaf 16 1339124367902014768958411672829531735013013424538592500754808444376437063036417169992689371062725596836368759495765637122909899021223088068205995095407986721379927170634703999478483534979216852274052620763655128589338218554411077258929209485631745 (-577323290001814107981/125000000000000000000:ℚ) true)
private def leaf_adv350Common_255_13 : ReplayLeaf 65 7 := (decodeReplayLeaf 16 725276674716499521727481822560071115542901761599407135998365503633363934484169370112136171489333853925103006542011142421067554774341174434450617399570550319737546011691189777711019142419298176041544636080976832553005882990106508469329841477734657 (-571636727961371369361/125000000000000000000:ℚ) true)
private def leaf_adv350Common_255_14 : ReplayLeaf 65 7 := (decodeReplayLeaf 16 1381329330832545224913550269652601004272339559572646867801498758290908937001103562989095056843585098350334410045500275958831395304691776705590981318038779516190294359056830777881693342297130051343238343111598516598839795045367241999891962325467395 (-1159790654405028052227/250000000000000000000:ℚ) true)
private def leaf_adv350Common_255_15 : ReplayLeaf 65 7 := (decodeReplayLeaf 16 1592812311008145071209047288690922390964062086702793558809512117535751547867663816631129775349460166453766759480184306098246932043841143032951181657909640329852785085971558838200101803068019054116097116346331613639909888747786502299487665488072963 (-230239121824642497141/50000000000000000000:ℚ) true)
private def leaf_adv350Common_255_16 : ReplayLeaf 65 7 := (decodeReplayLeaf 16 1348673667837046077084060051018955834666071135557529924144859091642970443958404169544142034788988172983733137996713254837100490232861911946349887485425097423325796745895331911016366027363131794165798833792290199806159868782625064618469436081406211 (-2314346580758495133411/500000000000000000000:ℚ) true)

private def tree_adv350Common_255 : ChartTree 65 7 :=
  .split 0 false
    (.split 2 false
      (.leaf leaf_adv350Common_255_0)
      (.split 2 true
        (.leaf leaf_adv350Common_255_1)
        (.split 0 true
          (.leaf leaf_adv350Common_255_2)
          (.leaf leaf_adv350Common_255_3))))
    (.split 2 false
      (.split 0 true
        (.split 2 true
          (.leaf leaf_adv350Common_255_4)
          (.leaf leaf_adv350Common_255_5))
        (.split 2 true
          (.leaf leaf_adv350Common_255_6)
          (.leaf leaf_adv350Common_255_7)))
      (.split 2 true
        (.split 0 true
          (.leaf leaf_adv350Common_255_8)
          (.leaf leaf_adv350Common_255_9))
        (.split 0 true
          (.split 1 false
            (.leaf leaf_adv350Common_255_10)
            (.split 1 true
              (.leaf leaf_adv350Common_255_11)
              (.split 2 false
                (.leaf leaf_adv350Common_255_12)
                (.leaf leaf_adv350Common_255_13))))
          (.split 1 false
            (.leaf leaf_adv350Common_255_14)
            (.split 1 true
              (.leaf leaf_adv350Common_255_15)
              (.leaf leaf_adv350Common_255_16))))))

private theorem support_adv350Common_255 : ∀ j, ((model_adv350Common_255.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_255_0_valid : leaf_adv350Common_255_0.Valid model_adv350Common_255 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_255) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false) leaf_adv350Common_255_0 (by decide +kernel)
private theorem leaf_adv350Common_255_1_valid : leaf_adv350Common_255_1.Valid model_adv350Common_255 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_255) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true false) leaf_adv350Common_255_1 (by decide +kernel)
private theorem leaf_adv350Common_255_2_valid : leaf_adv350Common_255_2.Valid model_adv350Common_255 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_255) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true true).bisect 0 true false) leaf_adv350Common_255_2 (by decide +kernel)
private theorem leaf_adv350Common_255_3_valid : leaf_adv350Common_255_3.Valid model_adv350Common_255 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_255) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true true).bisect 0 true true) leaf_adv350Common_255_3 (by decide +kernel)
private theorem leaf_adv350Common_255_4_valid : leaf_adv350Common_255_4.Valid model_adv350Common_255 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_255) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false) leaf_adv350Common_255_4 (by decide +kernel)
private theorem leaf_adv350Common_255_5_valid : leaf_adv350Common_255_5.Valid model_adv350Common_255 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_255) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 2 true true) leaf_adv350Common_255_5 (by decide +kernel)
private theorem leaf_adv350Common_255_6_valid : leaf_adv350Common_255_6.Valid model_adv350Common_255 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_255) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false) leaf_adv350Common_255_6 (by decide +kernel)
private theorem leaf_adv350Common_255_7_valid : leaf_adv350Common_255_7.Valid model_adv350Common_255 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_255) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true true) leaf_adv350Common_255_7 (by decide +kernel)
private theorem leaf_adv350Common_255_8_valid : leaf_adv350Common_255_8.Valid model_adv350Common_255 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_255) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false) leaf_adv350Common_255_8 (by decide +kernel)
private theorem leaf_adv350Common_255_9_valid : leaf_adv350Common_255_9.Valid model_adv350Common_255 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_255) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true) leaf_adv350Common_255_9 (by decide +kernel)
private theorem leaf_adv350Common_255_10_valid : leaf_adv350Common_255_10.Valid model_adv350Common_255 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_255) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false false) leaf_adv350Common_255_10 (by decide +kernel)
private theorem leaf_adv350Common_255_11_valid : leaf_adv350Common_255_11.Valid model_adv350Common_255 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_255) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 1 true false) leaf_adv350Common_255_11 (by decide +kernel)
private theorem leaf_adv350Common_255_12_valid : leaf_adv350Common_255_12.Valid model_adv350Common_255 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_255) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 false false) leaf_adv350Common_255_12 (by decide +kernel)
private theorem leaf_adv350Common_255_13_valid : leaf_adv350Common_255_13.Valid model_adv350Common_255 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_255) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 false true) leaf_adv350Common_255_13 (by decide +kernel)
private theorem leaf_adv350Common_255_14_valid : leaf_adv350Common_255_14.Valid model_adv350Common_255 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_255) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false false) leaf_adv350Common_255_14 (by decide +kernel)
private theorem leaf_adv350Common_255_15_valid : leaf_adv350Common_255_15.Valid model_adv350Common_255 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_255) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true false) leaf_adv350Common_255_15 (by decide +kernel)
private theorem leaf_adv350Common_255_16_valid : leaf_adv350Common_255_16.Valid model_adv350Common_255 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_255) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true true) leaf_adv350Common_255_16 (by decide +kernel)

private theorem valid_adv350Common_255 : tree_adv350Common_255.Valid model_adv350Common_255 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350Common_255_0_valid,⟨leaf_adv350Common_255_1_valid,⟨leaf_adv350Common_255_2_valid,leaf_adv350Common_255_3_valid⟩⟩⟩,⟨⟨⟨leaf_adv350Common_255_4_valid,leaf_adv350Common_255_5_valid⟩,⟨leaf_adv350Common_255_6_valid,leaf_adv350Common_255_7_valid⟩⟩,⟨⟨leaf_adv350Common_255_8_valid,leaf_adv350Common_255_9_valid⟩,⟨⟨leaf_adv350Common_255_10_valid,⟨leaf_adv350Common_255_11_valid,⟨leaf_adv350Common_255_12_valid,leaf_adv350Common_255_13_valid⟩⟩⟩,⟨leaf_adv350Common_255_14_valid,⟨leaf_adv350Common_255_15_valid,leaf_adv350Common_255_16_valid⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv350Common_255 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_255.orders model_adv350Common_255.signs := by
    simpa only [model_adv350Common_255,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_255.orders model_adv350Common_255.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_255.orders model_adv350Common_255.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_255.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_255_0_valid
    · exact cap_adv350Common_255_1_valid
    · exact cap_adv350Common_255_2_valid
    · exact cap_adv350Common_255_3_valid
    · exact cap_adv350Common_255_4_valid
    · exact cap_adv350Common_255_5_valid
    · exact cap_adv350Common_255_6_valid
  have hExtra : model_adv350Common_255.extra.eval (chartPoint p X)≤model_adv350Common_255.extra.bound := by
    simp only [model_adv350Common_255,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_255.signs i (model_adv350Common_255.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_255 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_255,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_255 valid_adv350Common_255
private def cap_adv350Common_256_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_256_2_valid : cap_adv350Common_256_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_256_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_256 : ChartReplay 64 12 3 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 34146787839741222834475800355917175846670375177356454838891454277450614711495755247438648778752010078928669916878901703230629051872566997557222305326850154380904532872324201111713876096858328313367472565078028141138471854921113725620312698216773410514889398142331241653743777801130013172711746091760290672846010 j.val
  caps := ![cap_adv350Common_255_2,cap_adv350Common_255_1,cap_adv350Common_256_2]
  extra := asRow 0 0

private def leaf_adv350Common_256_0 : ReplayLeaf 12 3 := (decodeReplayLeaf 16 3933689963934075234239265211445116881835444283479212934395805897033728633848346251091989760694616908213462815876322776882428490947669386118059158413099438246222406701666184965953748094812086468098024804210438553721108592051554770353289350776696962 (-566336870820621634251/125000000000000000000:ℚ) true)
private def leaf_adv350Common_256_1 : ReplayLeaf 12 3 := (decodeReplayLeaf 16 3357896524929281068255771246879757739348474264844981396747913039108499558084584948056826970401829637680987923188159427166003128711961444184167615926596667686310411686071217684803589501663734861131840705473169971424154932517437454765164928386093186 (-227042525208697166067/50000000000000000000:ℚ) true)
private def leaf_adv350Common_256_2 : ReplayLeaf 12 3 := (decodeReplayLeaf 16 3565883954820030700912959864862603075333311809964343326306435046366280173759531672318011057990796667230664624617563641461989968870700382567823560454131087968019786230512506049003689558553920573215324348192620441679167594257994290066527696418861186 (-2053534043661245589/500000000000000000:ℚ) true)

private def tree_adv350Common_256 : ChartTree 12 3 :=
  .split 2 true
    (.split 2 false
      (.leaf leaf_adv350Common_256_0)
      (.leaf leaf_adv350Common_256_1))
    (.leaf leaf_adv350Common_256_2)

private theorem support_adv350Common_256 : ∀ j, ((model_adv350Common_256.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_256_0_valid : leaf_adv350Common_256_0.Valid model_adv350Common_256 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_256) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false) leaf_adv350Common_256_0 (by decide +kernel)
private theorem leaf_adv350Common_256_1_valid : leaf_adv350Common_256_1.Valid model_adv350Common_256 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_256) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_adv350Common_256_1 (by decide +kernel)
private theorem leaf_adv350Common_256_2_valid : leaf_adv350Common_256_2.Valid model_adv350Common_256 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_256) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350Common_256_2 (by decide +kernel)

private theorem valid_adv350Common_256 : tree_adv350Common_256.Valid model_adv350Common_256 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350Common_256_0_valid,leaf_adv350Common_256_1_valid⟩,leaf_adv350Common_256_2_valid⟩

theorem middlePrimal_replay_adv350Common_256 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_256.orders model_adv350Common_256.signs := by
    simpa only [model_adv350Common_256,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_256.orders model_adv350Common_256.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_256.orders model_adv350Common_256.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_256.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_255_2_valid
    · exact cap_adv350Common_255_1_valid
    · exact cap_adv350Common_256_2_valid
  have hExtra : model_adv350Common_256.extra.eval (chartPoint p X)≤model_adv350Common_256.extra.bound := by
    simp only [model_adv350Common_256,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_256.signs i (model_adv350Common_256.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_256 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_256,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_256 valid_adv350Common_256
private def cap_adv350Common_257_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(10483721/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_257_1_valid : cap_adv350Common_257_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_257_1) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_257_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3653087954713/5000000000000:ℚ),(746249/2000000:ℚ),(26085389/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_257_6_valid : cap_adv350Common_257_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_257_6) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(456693084027/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(456693084027/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_257_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(728401203433/1250000000000:ℚ),(33210593/100000000:ℚ),(48539511/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_257_7_valid : cap_adv350Common_257_7.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_257_7) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(456693084027/1250000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(456693084027/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_257 : ChartReplay 64 48 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 1873316503139158248362928674690756149814869535193321288921904438285938023128109312964939501645350822948940654658158234446591131578312617511476936211557462915225085589933827051694267510121961809635490060007035778658479290020646068496322436143492520910773678533207327922304364210781160636399540458794547501626085783013336749958291462190944611220126091755569636749609535717495920748103849158800837676681828791247467240452309570846297033953137629065332266041801891240463011306803584398466233068386673726566849022459504206546924348448621355465730142041339023411419134291763758729736864476833005783438709128500685439854946595836300263827306902141010974279146998767525458377644264708364429956237454955388027515057392943194832099156459874403220930602195333181606269351073746389837142299084646258665631958381353456506283578522407039566684197051855555138157525240572705685974399245855961801501101104338000654671379381481817659135068167182383246916901657919566950000497632552568896429342088121474601598832348027618218358325672353271348031520240902825611291221577927455795508825784296407266127635184835270439337449358409278974795532627400455805818356385449324197664518284780099335164155390988633630061292426001620190362697657597696074697865888638620517897 j.val
  caps := ![cap_adv350Common_255_0,cap_adv350Common_257_1,cap_adv350Common_255_1,cap_adv350Common_255_2,cap_adv350Common_255_3,cap_adv350Common_255_4,cap_adv350Common_257_6,cap_adv350Common_257_7]
  extra := asRow 0 0

private def leaf_adv350Common_257_0 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 3903817181133979726064636982718247261531842647968199987392548165487067065994254402452596047881556123203745445154784443646450791188012741450719604175674464940510004927561479480724589841347590621951522748579638788869271699760381492984449371309744257 (-1124072117133045937239/250000000000000000000:ℚ) true)
private def leaf_adv350Common_257_1 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 3534915820414678236485144323860315077664909383581432791080231129212156428894827976970854932453267706268571724415663330295018374315560673757174312751690559477342959571484076427143412977901181389124450941570559076666786601915180695485288622005166337 (-57978809147509120671/12500000000000000000:ℚ) true)
private def leaf_adv350Common_257_2 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 2818814308229469450066409886002517075372362407054736294194906436897385523576186490389861415678465699998912642513326022092123447402078132208418700725261922775862787358468405224644472888582180672463340699430208925631064662406938299690328258573250693 (-1134047546527286228349/250000000000000000000:ℚ) true)
private def leaf_adv350Common_257_3 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 2694350114561795903467674330866606999354158630112072513243311139364605643142885741499840626041449222401087899981248158806271746393521015214060078757450844543555257556514481428860917198829534260395564364749763885380871678818631188637875207109906561 (-225355874336776260009/50000000000000000000:ℚ) true)
private def leaf_adv350Common_257_4 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 2688734891048301211281742971627146906207914853349924362116198744030992884485281192931682468549620129834953689944983437629125723316478277036212702863345388170601688117901277310838951176165866697231487459642155870600459444908248869510782217088671873 (-1125892723527568537083/250000000000000000000:ℚ) true)
private def leaf_adv350Common_257_5 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 3726602169006204214269128867628387012500312069600966888361604073545948310079340877799718757676837019137724727478527094244084833986334713466056414940820712694451211736454750324561413792269782344723515587789717517084676332140797635985510745698459783 (-1130003577756939492591/250000000000000000000:ℚ) true)
private def leaf_adv350Common_257_6 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 3983990677794064192726545715692096249474265186682661880384276426448063581994011414130946950331479782808458422627278622208269825744946558312609362092471575682192867712278768036087170068287131354625952563064128379616889143679001227075230212889022594 (-573578715024690998667/125000000000000000000:ℚ) true)
private def leaf_adv350Common_257_7 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 3980714208249039232938587196471797518913259423532083550261695509072748036689588533032376273957355614693350872398833325667241199504058862137094864659800724258052988286196976385622277459649419157437339673837177651129925530560369867964638799227220098 (-143276749251171683001/31250000000000000000:ℚ) true)
private def leaf_adv350Common_257_8 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 3396070725228997836341408644319019205516202241730884911764886959840292990604461976284930129734133710157349759553647822860572844515171190099108012096562723010552985220653335068647939315373311355742673895333255248820626700866547749456741919684812929 (-22978165715654920851/5000000000000000000:ℚ) true)
private def leaf_adv350Common_257_9 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 3780863709486255052894895861210877544826479664872726033500939524133294517759491463031639802118410663777184150952999846635965795785083815245606755984766201910325514755501237148968895179735896000847819623092335514886560111701405538700866908993687682 (-287181603108961757019/62500000000000000000:ℚ) true)
private def leaf_adv350Common_257_10 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 2203229753565777342579154111619210230984888373975820815072517290444569644254357714397413531194496523808645043507132100969922217577334368423640701302822945416057291170509689138473767146197599339104358163529173539232670828770627983708232288758251649 (-4447556319941667/976562500000000:ℚ) true)
private def leaf_adv350Common_257_11 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 1463189157923932348095125363677197167036176026039021812568412213305799117996680066819309636825059041371277834303432412500706685151406134679684777461799522706351278143899225508685765913821075001027421373794380162609378786061763467226311885131657474 (-2305671835612022559561/500000000000000000000:ℚ) true)
private def leaf_adv350Common_257_12 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 1179304929129985409420907467469251401260104120518487921048240371284032509417684538077023469348379787563892229404429196891083052612290944832235102418462470858799006027111677255083937872626412483788184111006775327996149026782424985948504471366606978 (-1139252488392548840097/250000000000000000000:ℚ) true)
private def leaf_adv350Common_257_13 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 2110360982551843322917282747899608556579323756791637994049693885155565523199332684162408212994928588843988100871450051038407102822291320212991142624501322135325466358576314725618106916533694568598266812973455528331189008885206055608610979543343233 (-1138232515956434931/250000000000000000:ℚ) true)
private def leaf_adv350Common_257_14 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 1501134926635460930171185171532065883606145231046070945532589315466468747171535672773374775270419036560014419097740344344021356006499341257514804770071206422435573795744549423307585751629576842782327726853496487416277183551137341900125125366837508 (-1154441536488399755967/250000000000000000000:ℚ) true)

private def tree_adv350Common_257 : ChartTree 48 8 :=
  .split 1 false
    (.split 2 false
      (.split 0 false
        (.leaf leaf_adv350Common_257_0)
        (.leaf leaf_adv350Common_257_1))
      (.split 2 true
        (.leaf leaf_adv350Common_257_2)
        (.split 1 true
          (.leaf leaf_adv350Common_257_3)
          (.leaf leaf_adv350Common_257_4))))
    (.split 2 false
      (.split 1 true
        (.leaf leaf_adv350Common_257_5)
        (.split 2 true
          (.leaf leaf_adv350Common_257_6)
          (.leaf leaf_adv350Common_257_7)))
      (.split 1 true
        (.leaf leaf_adv350Common_257_8)
        (.split 2 true
          (.leaf leaf_adv350Common_257_9)
          (.split 0 true
            (.split 0 false
              (.leaf leaf_adv350Common_257_10)
              (.split 1 true
                (.leaf leaf_adv350Common_257_11)
                (.leaf leaf_adv350Common_257_12)))
            (.split 0 false
              (.leaf leaf_adv350Common_257_13)
              (.leaf leaf_adv350Common_257_14))))))

private theorem support_adv350Common_257 : ∀ j, ((model_adv350Common_257.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_257_0_valid : leaf_adv350Common_257_0.Valid model_adv350Common_257 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_257) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 false false) leaf_adv350Common_257_0 (by decide +kernel)
private theorem leaf_adv350Common_257_1_valid : leaf_adv350Common_257_1.Valid model_adv350Common_257 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_257) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 false true) leaf_adv350Common_257_1 (by decide +kernel)
private theorem leaf_adv350Common_257_2_valid : leaf_adv350Common_257_2.Valid model_adv350Common_257 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_257) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false) leaf_adv350Common_257_2 (by decide +kernel)
private theorem leaf_adv350Common_257_3_valid : leaf_adv350Common_257_3.Valid model_adv350Common_257 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_257) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) leaf_adv350Common_257_3 (by decide +kernel)
private theorem leaf_adv350Common_257_4_valid : leaf_adv350Common_257_4.Valid model_adv350Common_257 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_257) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) leaf_adv350Common_257_4 (by decide +kernel)
private theorem leaf_adv350Common_257_5_valid : leaf_adv350Common_257_5.Valid model_adv350Common_257 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_257) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) leaf_adv350Common_257_5 (by decide +kernel)
private theorem leaf_adv350Common_257_6_valid : leaf_adv350Common_257_6.Valid model_adv350Common_257 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_257) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) leaf_adv350Common_257_6 (by decide +kernel)
private theorem leaf_adv350Common_257_7_valid : leaf_adv350Common_257_7.Valid model_adv350Common_257 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_257) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) leaf_adv350Common_257_7 (by decide +kernel)
private theorem leaf_adv350Common_257_8_valid : leaf_adv350Common_257_8.Valid model_adv350Common_257 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_257) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false) leaf_adv350Common_257_8 (by decide +kernel)
private theorem leaf_adv350Common_257_9_valid : leaf_adv350Common_257_9.Valid model_adv350Common_257 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_257) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false) leaf_adv350Common_257_9 (by decide +kernel)
private theorem leaf_adv350Common_257_10_valid : leaf_adv350Common_257_10.Valid model_adv350Common_257 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_257) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false false) leaf_adv350Common_257_10 (by decide +kernel)
private theorem leaf_adv350Common_257_11_valid : leaf_adv350Common_257_11.Valid model_adv350Common_257 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_257) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 1 true false) leaf_adv350Common_257_11 (by decide +kernel)
private theorem leaf_adv350Common_257_12_valid : leaf_adv350Common_257_12.Valid model_adv350Common_257 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_257) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 1 true true) leaf_adv350Common_257_12 (by decide +kernel)
private theorem leaf_adv350Common_257_13_valid : leaf_adv350Common_257_13.Valid model_adv350Common_257 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_257) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 0 false false) leaf_adv350Common_257_13 (by decide +kernel)
private theorem leaf_adv350Common_257_14_valid : leaf_adv350Common_257_14.Valid model_adv350Common_257 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_257) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 0 false true) leaf_adv350Common_257_14 (by decide +kernel)

private theorem valid_adv350Common_257 : tree_adv350Common_257.Valid model_adv350Common_257 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350Common_257_0_valid,leaf_adv350Common_257_1_valid⟩,⟨leaf_adv350Common_257_2_valid,⟨leaf_adv350Common_257_3_valid,leaf_adv350Common_257_4_valid⟩⟩⟩,⟨⟨leaf_adv350Common_257_5_valid,⟨leaf_adv350Common_257_6_valid,leaf_adv350Common_257_7_valid⟩⟩,⟨leaf_adv350Common_257_8_valid,⟨leaf_adv350Common_257_9_valid,⟨⟨leaf_adv350Common_257_10_valid,⟨leaf_adv350Common_257_11_valid,leaf_adv350Common_257_12_valid⟩⟩,⟨leaf_adv350Common_257_13_valid,leaf_adv350Common_257_14_valid⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv350Common_257 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_257.orders model_adv350Common_257.signs := by
    simpa only [model_adv350Common_257,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_257.orders model_adv350Common_257.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_257.orders model_adv350Common_257.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_257.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_255_0_valid
    · exact cap_adv350Common_257_1_valid
    · exact cap_adv350Common_255_1_valid
    · exact cap_adv350Common_255_2_valid
    · exact cap_adv350Common_255_3_valid
    · exact cap_adv350Common_255_4_valid
    · exact cap_adv350Common_257_6_valid
    · exact cap_adv350Common_257_7_valid
  have hExtra : model_adv350Common_257.extra.eval (chartPoint p X)≤model_adv350Common_257.extra.bound := by
    simp only [model_adv350Common_257,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_257.signs i (model_adv350Common_257.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_257 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_257,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_257 valid_adv350Common_257

private def model_adv350Common_258 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 22427479690598155676332617390480600999237664344272646677325930146029461216466373457259626349032656627847 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_258_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 3961810491519550158224871365791431421784977768214619270835560623659878618478694839732865836307976360439609444862131512260151958941767700043578416654613840942962655282952536104835038735275635316451593701521865917296246738390716839344315169357848610 (-57968480900303797053/12500000000000000000:ℚ) true)

private def tree_adv350Common_258 : ChartTree 4 0 :=
  .leaf leaf_adv350Common_258_0

private theorem support_adv350Common_258 : ∀ j, ((model_adv350Common_258.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_258_0_valid : leaf_adv350Common_258_0.Valid model_adv350Common_258 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_258) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_258_0 (by decide +kernel)

private theorem valid_adv350Common_258 : tree_adv350Common_258.Valid model_adv350Common_258 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_258_0_valid

theorem middlePrimal_replay_adv350Common_258 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_258.orders model_adv350Common_258.signs := by
    simpa only [model_adv350Common_258,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_258.orders model_adv350Common_258.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_258.orders model_adv350Common_258.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_258.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_258.extra.eval (chartPoint p X)≤model_adv350Common_258.extra.bound := by
    simp only [model_adv350Common_258,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_258.signs i (model_adv350Common_258.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_258 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_258,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_258 valid_adv350Common_258

private def model_adv350Common_259 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_259_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 3681111255447627063978839161980763403679865623459598055696611705858418651019067151571329717762142067176450019431564261726056004471817403164790367476900400028733040450689917539695819895967201773191642686590437552846004156461881364324144719659991041 (-2275301664394255933661/500000000000000000000:ℚ) true)

private def tree_adv350Common_259 : ChartTree 0 0 :=
  .leaf leaf_adv350Common_259_0

private theorem support_adv350Common_259 : ∀ j, ((model_adv350Common_259.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_259_0_valid : leaf_adv350Common_259_0.Valid model_adv350Common_259 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_259) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_259_0 (by decide +kernel)

private theorem valid_adv350Common_259 : tree_adv350Common_259.Valid model_adv350Common_259 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_259_0_valid

theorem middlePrimal_replay_adv350Common_259 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_259.orders model_adv350Common_259.signs := by
    simpa only [model_adv350Common_259,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_259.orders model_adv350Common_259.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_259.orders model_adv350Common_259.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_259.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_259.extra.eval (chartPoint p X)≤model_adv350Common_259.extra.bound := by
    simp only [model_adv350Common_259,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_259.signs i (model_adv350Common_259.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_259 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_259,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_259 valid_adv350Common_259

private def model_adv350Common_260 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_260_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 3171558002053717015620034506519111110917423353396900178384368158429791891343138497347117519156972426796029218038299438415010593721666804311679123652921447847435289014754814560891670933105700580506561628370894665896135895006959339408015905569308673 (-2275301649134005040741/500000000000000000000:ℚ) true)

private def tree_adv350Common_260 : ChartTree 0 0 :=
  .leaf leaf_adv350Common_260_0

private theorem support_adv350Common_260 : ∀ j, ((model_adv350Common_260.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_260_0_valid : leaf_adv350Common_260_0.Valid model_adv350Common_260 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_260) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_260_0 (by decide +kernel)

private theorem valid_adv350Common_260 : tree_adv350Common_260.Valid model_adv350Common_260 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_260_0_valid

theorem middlePrimal_replay_adv350Common_260 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_260.orders model_adv350Common_260.signs := by
    simpa only [model_adv350Common_260,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_260.orders model_adv350Common_260.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_260.orders model_adv350Common_260.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_260.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_260.extra.eval (chartPoint p X)≤model_adv350Common_260.extra.bound := by
    simp only [model_adv350Common_260,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_260.signs i (model_adv350Common_260.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_260 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_260,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_260 valid_adv350Common_260

private def model_adv350Common_261 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_261_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 2269689723183633924848112023503636325207948378551070279772139152186678798983468246276156260201066478491393535547765463592597256551605346397692885793387508762579184863645975681245424777268371779644206583804987730818634245193105537543425449163903010 (-2275301674394255933661/500000000000000000000:ℚ) true)

private def tree_adv350Common_261 : ChartTree 0 0 :=
  .leaf leaf_adv350Common_261_0

private theorem support_adv350Common_261 : ∀ j, ((model_adv350Common_261.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_261_0_valid : leaf_adv350Common_261_0.Valid model_adv350Common_261 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_261) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_261_0 (by decide +kernel)

private theorem valid_adv350Common_261 : tree_adv350Common_261.Valid model_adv350Common_261 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_261_0_valid

theorem middlePrimal_replay_adv350Common_261 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_261.orders model_adv350Common_261.signs := by
    simpa only [model_adv350Common_261,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_261.orders model_adv350Common_261.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_261.orders model_adv350Common_261.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_261.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_261.extra.eval (chartPoint p X)≤model_adv350Common_261.extra.bound := by
    simp only [model_adv350Common_261,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_261.signs i (model_adv350Common_261.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_261 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_261,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_261 valid_adv350Common_261

private def model_adv350Common_262 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_262_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 3461397262627921480711663135541339518713659585916451414329881090850124265310327122251386589761547234200536496820386973715466463539131391317891110410261441722992440789232318535827569737254641744661244953499986532807091777425604433641827710090866689 (-2275301649134005040741/500000000000000000000:ℚ) true)

private def tree_adv350Common_262 : ChartTree 0 0 :=
  .leaf leaf_adv350Common_262_0

private theorem support_adv350Common_262 : ∀ j, ((model_adv350Common_262.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_262_0_valid : leaf_adv350Common_262_0.Valid model_adv350Common_262 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_262) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_262_0 (by decide +kernel)

private theorem valid_adv350Common_262 : tree_adv350Common_262.Valid model_adv350Common_262 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_262_0_valid

theorem middlePrimal_replay_adv350Common_262 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_262.orders model_adv350Common_262.signs := by
    simpa only [model_adv350Common_262,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_262.orders model_adv350Common_262.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_262.orders model_adv350Common_262.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_262.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_262.extra.eval (chartPoint p X)≤model_adv350Common_262.extra.bound := by
    simp only [model_adv350Common_262,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_262.signs i (model_adv350Common_262.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_262 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_262,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_262 valid_adv350Common_262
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
    let O : Fin 8 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]]]
    let S : Fin 8 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,true],![true,true,true]],![![true,true,true],![false,true,true],![true,true,false]],![![true,true,true],![false,true,true],![false,true,true]],![![true,true,true],![false,true,true],![false,true,false]],![![true,true,true],![false,true,true],![true,false,true]],![![true,true,true],![false,true,true],![true,false,false]],![![true,true,true],![false,true,true],![false,false,true]],![![true,true,true],![false,true,true],![false,false,false]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350Common_255 p ha hb X h
  · exact middlePrimal_replay_adv350Common_256 p ha hb X h
  · exact middlePrimal_replay_adv350Common_257 p ha hb X h
  · exact middlePrimal_replay_adv350Common_258 p ha hb X h
  · exact middlePrimal_replay_adv350Common_259 p ha hb X h
  · exact middlePrimal_replay_adv350Common_260 p ha hb X h
  · exact middlePrimal_replay_adv350Common_261 p ha hb X h
  · exact middlePrimal_replay_adv350Common_262 p ha hb X h

#print axioms solution
