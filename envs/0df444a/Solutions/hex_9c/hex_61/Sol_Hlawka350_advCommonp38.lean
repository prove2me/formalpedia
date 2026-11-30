-- Prove2me | solution 1 for Hlawka350.advCommonp38
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:34:18.674317+00:00
-- url     : https://prove2.me/submissions/bdbe7ce1-9cb6-46c2-992f-4f42383503e7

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
private def cap_adv350Common_167_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_167_0_valid : cap_adv350Common_167_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_167_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_167_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_167_1_valid : cap_adv350Common_167_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_167_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_167_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_167_2_valid : cap_adv350Common_167_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_167_2) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_167_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_167_3_valid : cap_adv350Common_167_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_167_3) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_167_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_167_4_valid : cap_adv350Common_167_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_167_4) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_167_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_167_5_valid : cap_adv350Common_167_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_167_5) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_167_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_167_6_valid : cap_adv350Common_167_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_167_6) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_167 : ChartReplay 64 26 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 6359866114636357021338079021082498931620368870926105578476623777709531383502620486787240177641190321955187966992767314308276346360981537936890487574525454762500033373033533684238430788067890401653084063096949478248734265763061251478583631877654708249004035993341772907217543322104422003913835502078049260330166101324909416242348997292401663315343883893725238073029630096491346210498692930424121680042041223224369515676994986316321866836653195337776199585451042156489836945372656123319558412973781087449114048935904251901157489535089264654951005968006063547256408379584294221701282604091587446907289948274079829041535038408330127922847954624695335610420398543148272153828372 j.val
  caps := ![cap_adv350Common_167_0,cap_adv350Common_167_1,cap_adv350Common_167_2,cap_adv350Common_167_3,cap_adv350Common_167_4,cap_adv350Common_167_5,cap_adv350Common_167_6]
  extra := asRow 0 0

private def leaf_adv350Common_167_0 : ReplayLeaf 26 7 := (decodeReplayLeaf 16 2612433166549895222330272914815413611803656268163201387273855337018679797183994255602093298076354865596409631079579262675213101795870434290024132150938085067121126637453805828412182589138255641450940486697251568283980724280616986081825695297486981 (-577781703726575425803/125000000000000000000:ℚ) true)
private def leaf_adv350Common_167_1 : ReplayLeaf 26 7 := (decodeReplayLeaf 16 2546823420866093513387939856871150165426979352594936921826679479064146886846738007810149911750198800079224359929648710946827797927173635521194426709229490813829012383591429350091794755289344742730847866860618298758808027816778961902598127239987714 (-455474434232692026543/100000000000000000000:ℚ) true)
private def leaf_adv350Common_167_2 : ReplayLeaf 26 7 := (decodeReplayLeaf 16 2122394612754818749027701208865278573508746148889914108040913868500299184769615013548409987639961994188816733007091834636719431861536019455918666471085191835885059429662630053464203391216773994412851609910221290805199265589513288757399071502991489 (-3610013916931341897/781250000000000000:ℚ) true)
private def leaf_adv350Common_167_3 : ReplayLeaf 26 7 := (decodeReplayLeaf 16 2529759242618276155094497876133303018637198778337917903186322083708540104959378568611788826894898659151796773813967067024943894716477886025246674054200984304510771291022132905469851190003704487023869792324202618328271464618037302978944789550563459 (-454560683466810638289/100000000000000000000:ℚ) true)
private def leaf_adv350Common_167_4 : ReplayLeaf 26 7 := (decodeReplayLeaf 16 1778187592314402325027940843877814795233483072741027063536671931797434874792746422201449370417104679077390323934764984498013234661660139959879225467946343486014443287858171945519179341386575391282171630049949667335413740419783854182250144599884035 (-578237420770574501589/125000000000000000000:ℚ) true)
private def leaf_adv350Common_167_5 : ReplayLeaf 26 7 := (decodeReplayLeaf 16 1915923921725165727969584271033881175983516476613541981889600437911141637568326603474711879459841049358665623277434814353587863194575489955243980628218007125720885963865439276206210316618345360681103199265090275959591477292921258562118960471687683 (-1159173803979359220843/250000000000000000000:ℚ) true)
private def leaf_adv350Common_167_6 : ReplayLeaf 26 7 := (decodeReplayLeaf 16 3117429639533805047240533489376105028927689936054486563304436740745443407907000711791206526415115323402208972017311953682041164721421950369778528817677914635089512520496629384640460473992002888391174240926547288755624041449683943293160619001909381 (-2213616462529212861/500000000000000000:ℚ) true)
private def leaf_adv350Common_167_7 : ReplayLeaf 26 7 := (decodeReplayLeaf 16 2384568828432563875105578320044395742632827419946275507601009182896443369426066115204950450718523921700212639638048334799004528683073563934175920732490619287771342555902396182891465819507942449724183063723936395412428277296419461796461720824627335 (-444237323861649591837/100000000000000000000:ℚ) true)
private def leaf_adv350Common_167_8 : ReplayLeaf 26 7 := (decodeReplayLeaf 16 663581418161839073477425100454590652095897344272808536342540658150646990900641233004098656386713300986669530667793617507470756270652085197089858047571280818141831474671070567232463032248721988573181896481624875204536081233778191984009470745182723 (-2291454147846017275743/500000000000000000000:ℚ) true)
private def leaf_adv350Common_167_9 : ReplayLeaf 26 7 := (decodeReplayLeaf 16 663581392114907695040482775168994725730832357759689711834809939364291277236904689707327977301265117901116682319828928689821384832662934353667569871895486492212108343633152580917207746103863057708690177713726784616997501055045261286677750510199299 (-143215884441195588021/31250000000000000000:ℚ) true)

private def tree_adv350Common_167 : ChartTree 26 7 :=
  .split 2 true
    (.split 1 false
      (.leaf leaf_adv350Common_167_0)
      (.split 1 true
        (.leaf leaf_adv350Common_167_1)
        (.split 2 false
          (.split 0 false
            (.leaf leaf_adv350Common_167_2)
            (.split 0 true
              (.leaf leaf_adv350Common_167_3)
              (.leaf leaf_adv350Common_167_4)))
          (.leaf leaf_adv350Common_167_5))))
    (.split 1 false
      (.leaf leaf_adv350Common_167_6)
      (.split 1 true
        (.leaf leaf_adv350Common_167_7)
        (.split 2 false
          (.leaf leaf_adv350Common_167_8)
          (.leaf leaf_adv350Common_167_9))))

private theorem support_adv350Common_167 : ∀ j, ((model_adv350Common_167.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_167_0_valid : leaf_adv350Common_167_0.Valid model_adv350Common_167 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_167) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false) leaf_adv350Common_167_0 (by decide +kernel)
private theorem leaf_adv350Common_167_1_valid : leaf_adv350Common_167_1.Valid model_adv350Common_167 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_167) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true false) leaf_adv350Common_167_1 (by decide +kernel)
private theorem leaf_adv350Common_167_2_valid : leaf_adv350Common_167_2.Valid model_adv350Common_167 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_167) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 false false) leaf_adv350Common_167_2 (by decide +kernel)
private theorem leaf_adv350Common_167_3_valid : leaf_adv350Common_167_3.Valid model_adv350Common_167 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_167) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 false true).bisect 0 true false) leaf_adv350Common_167_3 (by decide +kernel)
private theorem leaf_adv350Common_167_4_valid : leaf_adv350Common_167_4.Valid model_adv350Common_167 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_167) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 false true).bisect 0 true true) leaf_adv350Common_167_4 (by decide +kernel)
private theorem leaf_adv350Common_167_5_valid : leaf_adv350Common_167_5.Valid model_adv350Common_167 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_167) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 2 false true) leaf_adv350Common_167_5 (by decide +kernel)
private theorem leaf_adv350Common_167_6_valid : leaf_adv350Common_167_6.Valid model_adv350Common_167 (((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_167) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false false) leaf_adv350Common_167_6 (by decide +kernel)
private theorem leaf_adv350Common_167_7_valid : leaf_adv350Common_167_7.Valid model_adv350Common_167 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_167) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 1 true false) leaf_adv350Common_167_7 (by decide +kernel)
private theorem leaf_adv350Common_167_8_valid : leaf_adv350Common_167_8.Valid model_adv350Common_167 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_167) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 2 false false) leaf_adv350Common_167_8 (by decide +kernel)
private theorem leaf_adv350Common_167_9_valid : leaf_adv350Common_167_9.Valid model_adv350Common_167 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_167) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 2 false true) leaf_adv350Common_167_9 (by decide +kernel)

private theorem valid_adv350Common_167 : tree_adv350Common_167.Valid model_adv350Common_167 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350Common_167_0_valid,⟨leaf_adv350Common_167_1_valid,⟨⟨leaf_adv350Common_167_2_valid,⟨leaf_adv350Common_167_3_valid,leaf_adv350Common_167_4_valid⟩⟩,leaf_adv350Common_167_5_valid⟩⟩⟩,⟨leaf_adv350Common_167_6_valid,⟨leaf_adv350Common_167_7_valid,⟨leaf_adv350Common_167_8_valid,leaf_adv350Common_167_9_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350Common_167 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_167.orders model_adv350Common_167.signs := by
    simpa only [model_adv350Common_167,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_167.orders model_adv350Common_167.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_167.orders model_adv350Common_167.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_167.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_167_0_valid
    · exact cap_adv350Common_167_1_valid
    · exact cap_adv350Common_167_2_valid
    · exact cap_adv350Common_167_3_valid
    · exact cap_adv350Common_167_4_valid
    · exact cap_adv350Common_167_5_valid
    · exact cap_adv350Common_167_6_valid
  have hExtra : model_adv350Common_167.extra.eval (chartPoint p X)≤model_adv350Common_167.extra.bound := by
    simp only [model_adv350Common_167,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_167.signs i (model_adv350Common_167.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_167 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_167,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_167 valid_adv350Common_167

private def model_adv350Common_168 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 1233682120265438553249356942913147754660128277690988 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_168_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 14 180898593315321544662623674612902490322564749366318364616365720415097531882664014485310245202678054102744984844892265562463832612089161945664198848059018203259299176497129127692863671751017682660747546646732503478306 (-42259022177312931/10000000000000000:ℚ) true)

private def tree_adv350Common_168 : ChartTree 2 0 :=
  .leaf leaf_adv350Common_168_0

private theorem support_adv350Common_168 : ∀ j, ((model_adv350Common_168.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_168_0_valid : leaf_adv350Common_168_0.Valid model_adv350Common_168 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_168) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_168_0 (by decide +kernel)

private theorem valid_adv350Common_168 : tree_adv350Common_168.Valid model_adv350Common_168 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_168_0_valid

theorem middlePrimal_replay_adv350Common_168 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_168.orders model_adv350Common_168.signs := by
    simpa only [model_adv350Common_168,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_168.orders model_adv350Common_168.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_168.orders model_adv350Common_168.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_168.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_168.extra.eval (chartPoint p X)≤model_adv350Common_168.extra.bound := by
    simp only [model_adv350Common_168,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_168.signs i (model_adv350Common_168.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_168 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_168,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_168 valid_adv350Common_168

private def model_adv350Common_169 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 1233682120265438553249356942913147754660128277690988 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_169_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 14 180898593315321542688018480526103131087510625660980985495815798321760161058595642263242683337666703262123422411308898837137546157686239373605079395617723625204223170479473395668921608139108315713176667480530972090402 (-1056475536037337463747/250000000000000000000:ℚ) true)

private def tree_adv350Common_169 : ChartTree 2 0 :=
  .leaf leaf_adv350Common_169_0

private theorem support_adv350Common_169 : ∀ j, ((model_adv350Common_169.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_169_0_valid : leaf_adv350Common_169_0.Valid model_adv350Common_169 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_169) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_169_0 (by decide +kernel)

private theorem valid_adv350Common_169 : tree_adv350Common_169.Valid model_adv350Common_169 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_169_0_valid

theorem middlePrimal_replay_adv350Common_169 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_169.orders model_adv350Common_169.signs := by
    simpa only [model_adv350Common_169,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_169.orders model_adv350Common_169.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_169.orders model_adv350Common_169.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_169.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_169.extra.eval (chartPoint p X)≤model_adv350Common_169.extra.bound := by
    simp only [model_adv350Common_169,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_169.signs i (model_adv350Common_169.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_169 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_169,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_169 valid_adv350Common_169

private def model_adv350Common_170 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_170_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 15 457375159541227390537465757849116264807261549695634540749755364077618442198740224271469877334281226033746381811542176464174544683870675884670464346550923227111959441871594562393008263538789227093050280472518173451108413458000326656 (-1974338675296622289/500000000000000000:ℚ) true)

private def tree_adv350Common_170 : ChartTree 0 0 :=
  .leaf leaf_adv350Common_170_0

private theorem support_adv350Common_170 : ∀ j, ((model_adv350Common_170.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_170_0_valid : leaf_adv350Common_170_0.Valid model_adv350Common_170 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_170) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_170_0 (by decide +kernel)

private theorem valid_adv350Common_170 : tree_adv350Common_170.Valid model_adv350Common_170 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_170_0_valid

theorem middlePrimal_replay_adv350Common_170 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_170.orders model_adv350Common_170.signs := by
    simpa only [model_adv350Common_170,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_170.orders model_adv350Common_170.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_170.orders model_adv350Common_170.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_170.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_170.extra.eval (chartPoint p X)≤model_adv350Common_170.extra.bound := by
    simp only [model_adv350Common_170,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_170.signs i (model_adv350Common_170.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_170 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_170,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_170 valid_adv350Common_170

private def model_adv350Common_171 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_171_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 1929551988785540456940759869304966304918582408968609387907710615106054657109696496830180469748300551658790780383161030686261868782969183880973964051132085447313628936843166911109342696048907855711900784417356918047253808686689586790744343960240128 (-975736603185954455817/250000000000000000000:ℚ) true)

private def tree_adv350Common_171 : ChartTree 0 0 :=
  .leaf leaf_adv350Common_171_0

private theorem support_adv350Common_171 : ∀ j, ((model_adv350Common_171.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_171_0_valid : leaf_adv350Common_171_0.Valid model_adv350Common_171 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_171) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_171_0 (by decide +kernel)

private theorem valid_adv350Common_171 : tree_adv350Common_171.Valid model_adv350Common_171 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_171_0_valid

theorem middlePrimal_replay_adv350Common_171 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_171.orders model_adv350Common_171.signs := by
    simpa only [model_adv350Common_171,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_171.orders model_adv350Common_171.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_171.orders model_adv350Common_171.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_171.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_171.extra.eval (chartPoint p X)≤model_adv350Common_171.extra.bound := by
    simp only [model_adv350Common_171,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_171.signs i (model_adv350Common_171.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_171 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_171,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_171 valid_adv350Common_171

private def model_adv350Common_172 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 108722317378374531686608043686445613324816960520724596642173206255080556221768 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_172_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 553094502763528604055889918453103573354226281224109595402415374302813614057367103736738579040346545517129370620389473191424342012105321504350311614391254584192981974737678218761113780331071015953781081732889411660143519727685843338198143402086400 (-106749533327613894981/25000000000000000000:ℚ) true)

private def tree_adv350Common_172 : ChartTree 3 0 :=
  .leaf leaf_adv350Common_172_0

private theorem support_adv350Common_172 : ∀ j, ((model_adv350Common_172.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_172_0_valid : leaf_adv350Common_172_0.Valid model_adv350Common_172 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_172) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_172_0 (by decide +kernel)

private theorem valid_adv350Common_172 : tree_adv350Common_172.Valid model_adv350Common_172 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_172_0_valid

theorem middlePrimal_replay_adv350Common_172 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_172.orders model_adv350Common_172.signs := by
    simpa only [model_adv350Common_172,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_172.orders model_adv350Common_172.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_172.orders model_adv350Common_172.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_172.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_172.extra.eval (chartPoint p X)≤model_adv350Common_172.extra.bound := by
    simp only [model_adv350Common_172,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_172.signs i (model_adv350Common_172.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_172 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_172,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_172 valid_adv350Common_172

private def model_adv350Common_173 : ChartReplay 64 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 15944967590564703977372268 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_173_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 8 13134410078882510932930816201062575664616528807349933865410885249195888201790982880071103540628039788600987924933275852800 (-2289148909943896689/500000000000000000:ℚ) true)

private def tree_adv350Common_173 : ChartTree 1 0 :=
  .leaf leaf_adv350Common_173_0

private theorem support_adv350Common_173 : ∀ j, ((model_adv350Common_173.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_173_0_valid : leaf_adv350Common_173_0.Valid model_adv350Common_173 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_173) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_173_0 (by decide +kernel)

private theorem valid_adv350Common_173 : tree_adv350Common_173.Valid model_adv350Common_173 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_173_0_valid

theorem middlePrimal_replay_adv350Common_173 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_173.orders model_adv350Common_173.signs := by
    simpa only [model_adv350Common_173,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_173.orders model_adv350Common_173.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_173.orders model_adv350Common_173.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_173.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_173.extra.eval (chartPoint p X)≤model_adv350Common_173.extra.bound := by
    simp only [model_adv350Common_173,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_173.signs i (model_adv350Common_173.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_173 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_173,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_173 valid_adv350Common_173

private def model_adv350Common_174 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_174_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 2198080796170888497646237472699936533270702752031449899976471052894830977381885785884899140570917157191223333955626499879160046177533930349076751542710130440833947620028723071269943022542852684485393951749910175903041402238140518385196574246133760 (-499650438077914182951/125000000000000000000:ℚ) true)

private def tree_adv350Common_174 : ChartTree 0 0 :=
  .leaf leaf_adv350Common_174_0

private theorem support_adv350Common_174 : ∀ j, ((model_adv350Common_174.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_174_0_valid : leaf_adv350Common_174_0.Valid model_adv350Common_174 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_174) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_174_0 (by decide +kernel)

private theorem valid_adv350Common_174 : tree_adv350Common_174.Valid model_adv350Common_174 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_174_0_valid

theorem middlePrimal_replay_adv350Common_174 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_174.orders model_adv350Common_174.signs := by
    simpa only [model_adv350Common_174,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_174.orders model_adv350Common_174.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_174.orders model_adv350Common_174.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_174.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_174.extra.eval (chartPoint p X)≤model_adv350Common_174.extra.bound := by
    simp only [model_adv350Common_174,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_174.signs i (model_adv350Common_174.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_174 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_174,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_174 valid_adv350Common_174

private def model_adv350Common_175 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_175_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 2245679036712638144453958218357681466408920032010854720493741438543448874095419801561380730365916777438580972375206085842344352356193999960833127326701490161892464924871840430069803905659798570648736372294960930262858366245149768209183190374088704 (-442034342211913181991/100000000000000000000:ℚ) true)

private def tree_adv350Common_175 : ChartTree 0 0 :=
  .leaf leaf_adv350Common_175_0

private theorem support_adv350Common_175 : ∀ j, ((model_adv350Common_175.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_175_0_valid : leaf_adv350Common_175_0.Valid model_adv350Common_175 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_175) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_175_0 (by decide +kernel)

private theorem valid_adv350Common_175 : tree_adv350Common_175.Valid model_adv350Common_175 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_175_0_valid

theorem middlePrimal_replay_adv350Common_175 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_175.orders model_adv350Common_175.signs := by
    simpa only [model_adv350Common_175,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_175.orders model_adv350Common_175.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_175.orders model_adv350Common_175.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_175.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_175.extra.eval (chartPoint p X)≤model_adv350Common_175.extra.bound := by
    simp only [model_adv350Common_175,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_175.signs i (model_adv350Common_175.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_175 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_175,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_175 valid_adv350Common_175

private def model_adv350Common_176 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_176_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 13 29291729933667834601310537786299941411362141587807554901885259245928178395100361315837876477622454602176203995434212741981445927001094754077803550081468795394549575072579575980730297844913110395535360 (-1041206363347949163/250000000000000000:ℚ) true)

private def tree_adv350Common_176 : ChartTree 0 0 :=
  .leaf leaf_adv350Common_176_0

private theorem support_adv350Common_176 : ∀ j, ((model_adv350Common_176.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_176_0_valid : leaf_adv350Common_176_0.Valid model_adv350Common_176 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_176) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_176_0 (by decide +kernel)

private theorem valid_adv350Common_176 : tree_adv350Common_176.Valid model_adv350Common_176 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_176_0_valid

theorem middlePrimal_replay_adv350Common_176 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_176.orders model_adv350Common_176.signs := by
    simpa only [model_adv350Common_176,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_176.orders model_adv350Common_176.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_176.orders model_adv350Common_176.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_176.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_176.extra.eval (chartPoint p X)≤model_adv350Common_176.extra.bound := by
    simp only [model_adv350Common_176,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_176.signs i (model_adv350Common_176.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_176 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_176,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_176 valid_adv350Common_176

private def model_adv350Common_177 : ChartReplay 64 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 15944967590564703977372268 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_177_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 11 124034856875938808845572477378927553280072037881392604907004158807900441682337579041180009563125673035469735401942176075981727890347333807146700944111518241155093192704 (-1129692662676020301/250000000000000000:ℚ) true)

private def tree_adv350Common_177 : ChartTree 1 0 :=
  .leaf leaf_adv350Common_177_0

private theorem support_adv350Common_177 : ∀ j, ((model_adv350Common_177.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_177_0_valid : leaf_adv350Common_177_0.Valid model_adv350Common_177 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_177) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_177_0 (by decide +kernel)

private theorem valid_adv350Common_177 : tree_adv350Common_177.Valid model_adv350Common_177 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_177_0_valid

theorem middlePrimal_replay_adv350Common_177 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_177.orders model_adv350Common_177.signs := by
    simpa only [model_adv350Common_177,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_177.orders model_adv350Common_177.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_177.orders model_adv350Common_177.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_177.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_177.extra.eval (chartPoint p X)≤model_adv350Common_177.extra.bound := by
    simp only [model_adv350Common_177,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_177.signs i (model_adv350Common_177.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_177 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_177,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_177 valid_adv350Common_177

private def model_adv350Common_178 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_178_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 3565309229279165776553992697161475637965818840417203038486519884834462797115438163813491532696116697654898402366263934981181082665488261676813519805426573926366741963135347466713703698557284550737504470226657868099528183492617182010279904719773730 (-2309947536250337448357/500000000000000000000:ℚ) true)

private def tree_adv350Common_178 : ChartTree 0 0 :=
  .leaf leaf_adv350Common_178_0

private theorem support_adv350Common_178 : ∀ j, ((model_adv350Common_178.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_178_0_valid : leaf_adv350Common_178_0.Valid model_adv350Common_178 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_178) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_178_0 (by decide +kernel)

private theorem valid_adv350Common_178 : tree_adv350Common_178.Valid model_adv350Common_178 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_178_0_valid

theorem middlePrimal_replay_adv350Common_178 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_178.orders model_adv350Common_178.signs := by
    simpa only [model_adv350Common_178,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_178.orders model_adv350Common_178.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_178.orders model_adv350Common_178.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_178.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_178.extra.eval (chartPoint p X)≤model_adv350Common_178.extra.bound := by
    simp only [model_adv350Common_178,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_178.signs i (model_adv350Common_178.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_178 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_178,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_178 valid_adv350Common_178

private def model_adv350Common_179 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_179_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 3565309229279165776553992697161493384454622144306558191685947600833003838058000820244364166508500557799779429036349308025164293827792656286890924576517160968012982564103519301624865730185628961603236104137964858998123357803377723632586236427272226 (-2309947536250337448357/500000000000000000000:ℚ) true)

private def tree_adv350Common_179 : ChartTree 0 0 :=
  .leaf leaf_adv350Common_179_0

private theorem support_adv350Common_179 : ∀ j, ((model_adv350Common_179.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_179_0_valid : leaf_adv350Common_179_0.Valid model_adv350Common_179 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_179) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_179_0 (by decide +kernel)

private theorem valid_adv350Common_179 : tree_adv350Common_179.Valid model_adv350Common_179 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_179_0_valid

theorem middlePrimal_replay_adv350Common_179 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_179.orders model_adv350Common_179.signs := by
    simpa only [model_adv350Common_179,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_179.orders model_adv350Common_179.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_179.orders model_adv350Common_179.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_179.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_179.extra.eval (chartPoint p X)≤model_adv350Common_179.extra.bound := by
    simp only [model_adv350Common_179,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_179.signs i (model_adv350Common_179.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_179 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_179,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_179 valid_adv350Common_179

private def model_adv350Common_180 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 3571492071678669738985286839993206633729192142594928 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_180_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 14 149747417410428720324824461254727616199385987294071947713871466543275810010072946359157288045800714177031192544290476232561473062988898047139581704218880347564260507624308327381906415746372321223234449244129793110016 (-2190156372956827287/500000000000000000:ℚ) true)

private def tree_adv350Common_180 : ChartTree 2 0 :=
  .leaf leaf_adv350Common_180_0

private theorem support_adv350Common_180 : ∀ j, ((model_adv350Common_180.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_180_0_valid : leaf_adv350Common_180_0.Valid model_adv350Common_180 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_180) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_180_0 (by decide +kernel)

private theorem valid_adv350Common_180 : tree_adv350Common_180.Valid model_adv350Common_180 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_180_0_valid

theorem middlePrimal_replay_adv350Common_180 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_180.orders model_adv350Common_180.signs := by
    simpa only [model_adv350Common_180,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_180.orders model_adv350Common_180.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_180.orders model_adv350Common_180.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_180.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_180.extra.eval (chartPoint p X)≤model_adv350Common_180.extra.bound := by
    simp only [model_adv350Common_180,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_180.signs i (model_adv350Common_180.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_180 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_180,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_180 valid_adv350Common_180

private def model_adv350Common_181 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 2226616993327782483927860971414769751844917861220492 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_181_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 12 6296242022248704855858156613602437637740418182793034208368573054017221475178634731792247951721990309451175464897299660092840016999557472619823666017372835028733881823152296735333048320 (-2315083790386304643771/500000000000000000000:ℚ) true)

private def tree_adv350Common_181 : ChartTree 2 0 :=
  .leaf leaf_adv350Common_181_0

private theorem support_adv350Common_181 : ∀ j, ((model_adv350Common_181.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_181_0_valid : leaf_adv350Common_181_0.Valid model_adv350Common_181 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_181) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_181_0 (by decide +kernel)

private theorem valid_adv350Common_181 : tree_adv350Common_181.Valid model_adv350Common_181 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_181_0_valid

theorem middlePrimal_replay_adv350Common_181 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_181.orders model_adv350Common_181.signs := by
    simpa only [model_adv350Common_181,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_181.orders model_adv350Common_181.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_181.orders model_adv350Common_181.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_181.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_181.extra.eval (chartPoint p X)≤model_adv350Common_181.extra.bound := by
    simp only [model_adv350Common_181,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_181.signs i (model_adv350Common_181.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_181 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_181,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_181 valid_adv350Common_181

private def model_adv350Common_182 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_182_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 3565309229279165890009498305001640825393335144111598444512600970669828527805768377141988201522838236525425823924361604996467993523685439045541130536046692709088583994115561529111930537720186828173868906224728590203632347007088633513470527287435298 (-230994757580813194821/50000000000000000000:ℚ) true)

private def tree_adv350Common_182 : ChartTree 0 0 :=
  .leaf leaf_adv350Common_182_0

private theorem support_adv350Common_182 : ∀ j, ((model_adv350Common_182.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_182_0_valid : leaf_adv350Common_182_0.Valid model_adv350Common_182 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_182) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_182_0 (by decide +kernel)

private theorem valid_adv350Common_182 : tree_adv350Common_182.Valid model_adv350Common_182 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_182_0_valid

theorem middlePrimal_replay_adv350Common_182 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_182.orders model_adv350Common_182.signs := by
    simpa only [model_adv350Common_182,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_182.orders model_adv350Common_182.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_182.orders model_adv350Common_182.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_182.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_182.extra.eval (chartPoint p X)≤model_adv350Common_182.extra.bound := by
    simp only [model_adv350Common_182,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_182.signs i (model_adv350Common_182.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_182 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_182,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_182 valid_adv350Common_182

private def model_adv350Common_183 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 68757013295427409424212578348233723165145146670080393958429300631144010789400 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_183_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3426174987108254001639507900309011302560201023590302437970061761673844929905958476211394692157350775643321827445890834547609518286733607371094426786857939320685958564658870331553683654150012179915886862012459270877226903736605063838697578847494178 (-520071070998901890003/125000000000000000000:ℚ) true)

private def tree_adv350Common_183 : ChartTree 3 0 :=
  .leaf leaf_adv350Common_183_0

private theorem support_adv350Common_183 : ∀ j, ((model_adv350Common_183.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_183_0_valid : leaf_adv350Common_183_0.Valid model_adv350Common_183 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_183) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_183_0 (by decide +kernel)

private theorem valid_adv350Common_183 : tree_adv350Common_183.Valid model_adv350Common_183 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_183_0_valid

theorem middlePrimal_replay_adv350Common_183 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_183.orders model_adv350Common_183.signs := by
    simpa only [model_adv350Common_183,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_183.orders model_adv350Common_183.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_183.orders model_adv350Common_183.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_183.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_183.extra.eval (chartPoint p X)≤model_adv350Common_183.extra.bound := by
    simp only [model_adv350Common_183,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_183.signs i (model_adv350Common_183.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_183 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_183,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_183 valid_adv350Common_183

private def model_adv350Common_184 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 2204182577470411365666081809585499128086207331859052 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_184_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 3321623255728492638789530784613583878269528535171247679995934006970851330314360889480835051908605746226733025690146200246470148130658971716212685578923097422288623854068544438511625238743356992976669266734129603787477386391505107347365063165218850 (-2181932190736071373137/500000000000000000000:ℚ) true)

private def tree_adv350Common_184 : ChartTree 2 0 :=
  .leaf leaf_adv350Common_184_0

private theorem support_adv350Common_184 : ∀ j, ((model_adv350Common_184.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_184_0_valid : leaf_adv350Common_184_0.Valid model_adv350Common_184 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_184) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_184_0 (by decide +kernel)

private theorem valid_adv350Common_184 : tree_adv350Common_184.Valid model_adv350Common_184 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_184_0_valid

theorem middlePrimal_replay_adv350Common_184 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_184.orders model_adv350Common_184.signs := by
    simpa only [model_adv350Common_184,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_184.orders model_adv350Common_184.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_184.orders model_adv350Common_184.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_184.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_184.extra.eval (chartPoint p X)≤model_adv350Common_184.extra.bound := by
    simp only [model_adv350Common_184,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_184.signs i (model_adv350Common_184.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_184 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_184,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_184 valid_adv350Common_184

private def model_adv350Common_185 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 2058798847347469460700311975820384244090523054275180 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_185_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 2801052436877749097446297058919061988145033036689221288058064393315726421200934029703628211654277416641466992221133511964440682824631250376949432480845392782201377014377421739981265428992327790833100043118641061658198767058952916454565621365968896 (-23192500589739765867/5000000000000000000:ℚ) true)

private def tree_adv350Common_185 : ChartTree 2 0 :=
  .leaf leaf_adv350Common_185_0

private theorem support_adv350Common_185 : ∀ j, ((model_adv350Common_185.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_185_0_valid : leaf_adv350Common_185_0.Valid model_adv350Common_185 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_185) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_185_0 (by decide +kernel)

private theorem valid_adv350Common_185 : tree_adv350Common_185.Valid model_adv350Common_185 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_185_0_valid

theorem middlePrimal_replay_adv350Common_185 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_185.orders model_adv350Common_185.signs := by
    simpa only [model_adv350Common_185,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_185.orders model_adv350Common_185.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_185.orders model_adv350Common_185.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_185.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_185.extra.eval (chartPoint p X)≤model_adv350Common_185.extra.bound := by
    simp only [model_adv350Common_185,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_185.signs i (model_adv350Common_185.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_185 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_185,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_185 valid_adv350Common_185

private def model_adv350Common_186 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 2192268035207235986884633082003063354230549200796268 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_186_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 866294133187095088490714862611645363089213320026697703339089471951393905968950075153601903283864397978508930300065567960446784267995936942009437205174482470884015177536611723019860196216371629451564550296244880428931881866762506274 (-2246776369549294136067/500000000000000000000:ℚ) true)

private def tree_adv350Common_186 : ChartTree 2 0 :=
  .leaf leaf_adv350Common_186_0

private theorem support_adv350Common_186 : ∀ j, ((model_adv350Common_186.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_186_0_valid : leaf_adv350Common_186_0.Valid model_adv350Common_186 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_186) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_186_0 (by decide +kernel)

private theorem valid_adv350Common_186 : tree_adv350Common_186.Valid model_adv350Common_186 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_186_0_valid

theorem middlePrimal_replay_adv350Common_186 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_186.orders model_adv350Common_186.signs := by
    simpa only [model_adv350Common_186,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_186.orders model_adv350Common_186.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_186.orders model_adv350Common_186.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_186.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_186.extra.eval (chartPoint p X)≤model_adv350Common_186.extra.bound := by
    simp only [model_adv350Common_186,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_186.signs i (model_adv350Common_186.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_186 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_186,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_186 valid_adv350Common_186

private def model_adv350Common_187 : ChartReplay 64 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 15944967590564703977372268 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_187_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 15 857500418679963650724990992998600412955071368540305962224568567438850641204641670756178248287454460965438294219954808694365327564855907890045166203910907385067565533341009667397102193842865405503526198024968201751494437192903421986 (-1111984712888952213/250000000000000000:ℚ) true)

private def tree_adv350Common_187 : ChartTree 1 0 :=
  .leaf leaf_adv350Common_187_0

private theorem support_adv350Common_187 : ∀ j, ((model_adv350Common_187.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_187_0_valid : leaf_adv350Common_187_0.Valid model_adv350Common_187 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_187) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_187_0 (by decide +kernel)

private theorem valid_adv350Common_187 : tree_adv350Common_187.Valid model_adv350Common_187 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_187_0_valid

theorem middlePrimal_replay_adv350Common_187 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_187.orders model_adv350Common_187.signs := by
    simpa only [model_adv350Common_187,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_187.orders model_adv350Common_187.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_187.orders model_adv350Common_187.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_187.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_187.extra.eval (chartPoint p X)≤model_adv350Common_187.extra.bound := by
    simp only [model_adv350Common_187,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_187.signs i (model_adv350Common_187.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_187 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_187,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_187 valid_adv350Common_187

private def model_adv350Common_188 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 272957339081583788864046464296927113783390709546524893566421137329515827522948 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_188_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3713995584453697677069820231525214560471284583621793628754228642843864461410346469586528528995609714273788162545024408672637589160732242472989278558973128908978893776797065935330692042347116075413956079085853716944848559191883780397459300458430498 (-2171471516726688716127/500000000000000000000:ℚ) true)

private def tree_adv350Common_188 : ChartTree 3 0 :=
  .leaf leaf_adv350Common_188_0

private theorem support_adv350Common_188 : ∀ j, ((model_adv350Common_188.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_188_0_valid : leaf_adv350Common_188_0.Valid model_adv350Common_188 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_188) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_188_0 (by decide +kernel)

private theorem valid_adv350Common_188 : tree_adv350Common_188.Valid model_adv350Common_188 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_188_0_valid

theorem middlePrimal_replay_adv350Common_188 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_188.orders model_adv350Common_188.signs := by
    simpa only [model_adv350Common_188,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_188.orders model_adv350Common_188.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_188.orders model_adv350Common_188.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_188.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_188.extra.eval (chartPoint p X)≤model_adv350Common_188.extra.bound := by
    simp only [model_adv350Common_188,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_188.signs i (model_adv350Common_188.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_188 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_188,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_188 valid_adv350Common_188

private def model_adv350Common_189 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 12496212541733588086990343381067044796181845323661166333581091286379885957639021416343228320203454388448 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_189_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 15 618991732118234935934367827537267504309469725745499571365448100912822635541295809219576026975705193604578915007398832132576070369917528935547052891441062976251864563705160960698794446809535890759670401654788313483688505122067861504 (-2253388336198689261/500000000000000000:ℚ) true)

private def tree_adv350Common_189 : ChartTree 4 0 :=
  .leaf leaf_adv350Common_189_0

private theorem support_adv350Common_189 : ∀ j, ((model_adv350Common_189.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_189_0_valid : leaf_adv350Common_189_0.Valid model_adv350Common_189 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_189) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_189_0 (by decide +kernel)

private theorem valid_adv350Common_189 : tree_adv350Common_189.Valid model_adv350Common_189 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_189_0_valid

theorem middlePrimal_replay_adv350Common_189 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_189.orders model_adv350Common_189.signs := by
    simpa only [model_adv350Common_189,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_189.orders model_adv350Common_189.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_189.orders model_adv350Common_189.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_189.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_189.extra.eval (chartPoint p X)≤model_adv350Common_189.extra.bound := by
    simp only [model_adv350Common_189,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_189.signs i (model_adv350Common_189.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_189 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_189,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_189 valid_adv350Common_189

private def model_adv350Common_190 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 12907956620291975943801392439645925467860215537937436720156898204268504968656752434081916611227081013868 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_190_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 15 825708203429609422462134619490337580927814867158567470262966428961481902591140259338457468368329851914034411930685379949508151318232499052575696668541900941585257588305094347053174939538875691083942953605466757163291453766853312546 (-53537868695017691997/12500000000000000000:ℚ) true)

private def tree_adv350Common_190 : ChartTree 4 0 :=
  .leaf leaf_adv350Common_190_0

private theorem support_adv350Common_190 : ∀ j, ((model_adv350Common_190.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_190_0_valid : leaf_adv350Common_190_0.Valid model_adv350Common_190 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_190) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_190_0 (by decide +kernel)

private theorem valid_adv350Common_190 : tree_adv350Common_190.Valid model_adv350Common_190 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_190_0_valid

theorem middlePrimal_replay_adv350Common_190 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_190.orders model_adv350Common_190.signs := by
    simpa only [model_adv350Common_190,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_190.orders model_adv350Common_190.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_190.orders model_adv350Common_190.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_190.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_190.extra.eval (chartPoint p X)≤model_adv350Common_190.extra.bound := by
    simp only [model_adv350Common_190,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_190.signs i (model_adv350Common_190.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_190 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_190,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_190 valid_adv350Common_190

private def model_adv350Common_191 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 12526203538556574357662990508831816939826457786208870073210052800208881969619503363877128363984460741228 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_191_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 15 808665495169392803877859758057158285041512449096925554795274323230952222692610759705910519498555665813721980923071190096139191053607288171094271165843744651937434749643571134874009313449012159866321049394694266102440205132167335970 (-1048656836913136309053/250000000000000000000:ℚ) true)

private def tree_adv350Common_191 : ChartTree 4 0 :=
  .leaf leaf_adv350Common_191_0

private theorem support_adv350Common_191 : ∀ j, ((model_adv350Common_191.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_191_0_valid : leaf_adv350Common_191_0.Valid model_adv350Common_191 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_191) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_191_0 (by decide +kernel)

private theorem valid_adv350Common_191 : tree_adv350Common_191.Valid model_adv350Common_191 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_191_0_valid

theorem middlePrimal_replay_adv350Common_191 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_191.orders model_adv350Common_191.signs := by
    simpa only [model_adv350Common_191,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_191.orders model_adv350Common_191.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_191.orders model_adv350Common_191.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_191.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_191.extra.eval (chartPoint p X)≤model_adv350Common_191.extra.bound := by
    simp only [model_adv350Common_191,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_191.signs i (model_adv350Common_191.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_191 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_191,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_191 valid_adv350Common_191

private def model_adv350Common_192 : ChartReplay 64 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 15944967590564703977372268 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_192_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 15 856585988320445579096245858022039334331804721011166100405745024129387451527579317199746960827117439775410523792536453994487947097370468209635167956935120703722430853437576748367561386842640102797612341678559242939586313899039703074 (-555399466835697440469/125000000000000000000:ℚ) true)

private def tree_adv350Common_192 : ChartTree 1 0 :=
  .leaf leaf_adv350Common_192_0

private theorem support_adv350Common_192 : ∀ j, ((model_adv350Common_192.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_192_0_valid : leaf_adv350Common_192_0.Valid model_adv350Common_192 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_192) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_192_0 (by decide +kernel)

private theorem valid_adv350Common_192 : tree_adv350Common_192.Valid model_adv350Common_192 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_192_0_valid

theorem middlePrimal_replay_adv350Common_192 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_192.orders model_adv350Common_192.signs := by
    simpa only [model_adv350Common_192,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_192.orders model_adv350Common_192.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_192.orders model_adv350Common_192.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_192.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_192.extra.eval (chartPoint p X)≤model_adv350Common_192.extra.bound := by
    simp only [model_adv350Common_192,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_192.signs i (model_adv350Common_192.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_192 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_192,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_192 valid_adv350Common_192

private def model_adv350Common_193 : ChartReplay 64 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 15944967590564703977372268 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_193_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 13 39484821664071967238525277596239111498205219589882028775118124230198932867198140675619231397470857460978725098571063416176519170132311238173014581616231493350461487986018346374126363668819228111699968 (-287747626898552631/62500000000000000:ℚ) true)

private def tree_adv350Common_193 : ChartTree 1 0 :=
  .leaf leaf_adv350Common_193_0

private theorem support_adv350Common_193 : ∀ j, ((model_adv350Common_193.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_193_0_valid : leaf_adv350Common_193_0.Valid model_adv350Common_193 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_193) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_193_0 (by decide +kernel)

private theorem valid_adv350Common_193 : tree_adv350Common_193.Valid model_adv350Common_193 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_193_0_valid

theorem middlePrimal_replay_adv350Common_193 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_193.orders model_adv350Common_193.signs := by
    simpa only [model_adv350Common_193,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_193.orders model_adv350Common_193.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_193.orders model_adv350Common_193.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_193.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_193.extra.eval (chartPoint p X)≤model_adv350Common_193.extra.bound := by
    simp only [model_adv350Common_193,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_193.signs i (model_adv350Common_193.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_193 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_193,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_193 valid_adv350Common_193
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (7/2 : ℝ)≤p) (hb : p≤(15/4 : ℝ))
    (i : Fin 27) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 27 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]]]
    let S : Fin 27 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![true,false,false]],![![true,true,true],![false,false,true],![false,false,false]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,false,false]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350Common_167 p ha hb X h
  · exact middlePrimal_replay_adv350Common_168 p ha hb X h
  · exact middlePrimal_replay_adv350Common_169 p ha hb X h
  · exact middlePrimal_replay_adv350Common_170 p ha hb X h
  · exact middlePrimal_replay_adv350Common_171 p ha hb X h
  · exact middlePrimal_replay_adv350Common_172 p ha hb X h
  · exact middlePrimal_replay_adv350Common_173 p ha hb X h
  · exact middlePrimal_replay_adv350Common_174 p ha hb X h
  · exact middlePrimal_replay_adv350Common_175 p ha hb X h
  · exact middlePrimal_replay_adv350Common_176 p ha hb X h
  · exact middlePrimal_replay_adv350Common_177 p ha hb X h
  · exact middlePrimal_replay_adv350Common_178 p ha hb X h
  · exact middlePrimal_replay_adv350Common_179 p ha hb X h
  · exact middlePrimal_replay_adv350Common_180 p ha hb X h
  · exact middlePrimal_replay_adv350Common_181 p ha hb X h
  · exact middlePrimal_replay_adv350Common_182 p ha hb X h
  · exact middlePrimal_replay_adv350Common_183 p ha hb X h
  · exact middlePrimal_replay_adv350Common_184 p ha hb X h
  · exact middlePrimal_replay_adv350Common_185 p ha hb X h
  · exact middlePrimal_replay_adv350Common_186 p ha hb X h
  · exact middlePrimal_replay_adv350Common_187 p ha hb X h
  · exact middlePrimal_replay_adv350Common_188 p ha hb X h
  · exact middlePrimal_replay_adv350Common_189 p ha hb X h
  · exact middlePrimal_replay_adv350Common_190 p ha hb X h
  · exact middlePrimal_replay_adv350Common_191 p ha hb X h
  · exact middlePrimal_replay_adv350Common_192 p ha hb X h
  · exact middlePrimal_replay_adv350Common_193 p ha hb X h

#print axioms solution
