-- Prove2me | solution 1 for Hlawka350.advCommonp49
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:40:49.935183+00:00
-- url     : https://prove2.me/submissions/3fef17bb-afa6-4758-b7ac-48eb72a63ba9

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
private def cap_adv350Common_220_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_220_0_valid : cap_adv350Common_220_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_220_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_220_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_220_1_valid : cap_adv350Common_220_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_220_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_220_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_220_2_valid : cap_adv350Common_220_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_220_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_220_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_220_3_valid : cap_adv350Common_220_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_220_3) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_220_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_220_4_valid : cap_adv350Common_220_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_220_4) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_220_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_220_5_valid : cap_adv350Common_220_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_220_5) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_220_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_220_6_valid : cap_adv350Common_220_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_220_6) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_220_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(10483721/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_220_7_valid : cap_adv350Common_220_7.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_220_7) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_220_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_220_8_valid : cap_adv350Common_220_8.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_220_8) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_220 : ChartReplay 64 59 9 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 368354907475291185348004709101523171705513019724076189180796399579869713997652068259347282703739334957817062235070117665421156016725695149917649927813763372202555808738629626225336735361258692662908339903435805739440771145869933923253168070379129493777068645618598810901175145132514612033990010994714241314208185572829976268856821372313621598483850188306774560805904316270201713537945632881988325551617549249477097228091051263401539001792899262166459393350598296266419618424110790790242761397905254654369319585642679824736016934674575316306128338895543246085332621118685862957487220808561435883264887178788142901732977559515542379845028908159951162354368535835873148060088449004522542073250097757476759468325836130624335915988503825058753816162449235109160819632298944789953429263822122980716190001371641818972362035607060888315985897688529350268237805179577917908388419448433296720112690166785581367528145471449139545751591750902789300416232506523623172002234887893885175243159063517403215326118301338156223833390318122868003827912740423782240441901847542052219983964139827091158723933643193324311072779344907845159713209975418765263237551346298511057918426072891006786412653925911016661274705386333557701957104810744113556365915986728193791950085486109035577890989229438222815742108309495795609566346165522878140742344276279880341100619668235248203138718830677036156664591424196744300954088678096096940697399656215423357495632860120446363581522347091227825630761450314681253081111490380407851379220281904130715551035251343644 j.val
  caps := ![cap_adv350Common_220_0,cap_adv350Common_220_1,cap_adv350Common_220_2,cap_adv350Common_220_3,cap_adv350Common_220_4,cap_adv350Common_220_5,cap_adv350Common_220_6,cap_adv350Common_220_7,cap_adv350Common_220_8]
  extra := asRow 0 0

private def leaf_adv350Common_220_0 : ReplayLeaf 59 9 := (decodeReplayLeaf 16 1584834422443175099159743742626231388806308620716182541081800336301245965943717213559510073653567008182515956605361556394959878434121748593487860673819106500803878280050768013136718716460173370373514435808070855120296361670510723549295836965761154 (-1154610410523194707839/250000000000000000000:ℚ) true)
private def leaf_adv350Common_220_1 : ReplayLeaf 59 9 := (decodeReplayLeaf 16 2058907118945869037018450802262110113618044080457395066445755665025777655837323169240084302150374704086917956680227225423605072005685649049930840476011832051203206550421220277240375105925327437195548741522596962101287994794880612703568862418608258 (-56323724786147244423/12500000000000000000:ℚ) true)
private def leaf_adv350Common_220_2 : ReplayLeaf 59 9 := (decodeReplayLeaf 16 3529588363399052024488881085021310997615979648824870615926162852862649601431575751745574217975385035081006544124990379792862159842136516107029957066351092616279738839431946314479607331258410790088637769814630016598116515840885623902230728685834370 (-1130965683598844337/250000000000000000:ℚ) true)
private def leaf_adv350Common_220_3 : ReplayLeaf 59 9 := (decodeReplayLeaf 16 595377997192165222086272441318881914969741088003284484145879133199713411688702177192242176715117983613648606916722933162774968945173405125765948518958793767328512012302153665534151690680589271544074438659195920954483590324000671734615864109007105 (-575411427405654253917/125000000000000000000:ℚ) true)
private def leaf_adv350Common_220_4 : ReplayLeaf 59 9 := (decodeReplayLeaf 16 1866505599759484649819695879561642126405011779422219513252714412110921052795744630113070738961798360487734077467746950052934758708739994126903407966003600386436728661797035204870872640363059368258573726157107642413754424171134556411719165909262595 (-567478888502431166403/125000000000000000000:ℚ) true)
private def leaf_adv350Common_220_5 : ReplayLeaf 59 9 := (decodeReplayLeaf 16 2911998116878426354029510672731891818720091373132325603576391092862487444122308252159472728288985021160193952280968406573997428764362502557925020304131452158885123729698512201839471290459282954811809385122692002992178950467331091491486146622779522 (-1144541019306208850571/250000000000000000000:ℚ) true)
private def leaf_adv350Common_220_6 : ReplayLeaf 59 9 := (decodeReplayLeaf 16 2204269547066404292146502174900216038202246132785772170279571687595315865675819561585660702620887926467330561707390851516076732394697914365556059441325162787403470980944822368570697086491769333886169618039733503295424199013409426832069793251414151 (-458777259173249043/100000000000000000:ℚ) true)
private def leaf_adv350Common_220_7 : ReplayLeaf 59 9 := (decodeReplayLeaf 16 3367586009448990424620228260067472534264223750198066243796438177888749059752393745223421230902786049771216335240923157578287042471921259355099436636055469039874742213863544589597987765748260014690373972625478742404388474469376884626579543925575810 (-56819518247179760247/12500000000000000000:ℚ) true)
private def leaf_adv350Common_220_8 : ReplayLeaf 59 9 := (decodeReplayLeaf 16 2421599828914081059234664450360395323456173102452811733503783422954300311111514456087555922969016652506323386016344426054318723841957905179592773893111024987525561463926830234252157000802735199517438539115802995667261666457004406996648704772715016 (-223390208614187358327/50000000000000000000:ℚ) true)
private def leaf_adv350Common_220_9 : ReplayLeaf 59 9 := (decodeReplayLeaf 16 2933029008352797682139940966200571654011079723369675228775038756521113961898017184470145812425716957243880073790546895824285803603774810011302675515788712125229372751098577015785230759147882727886990223659577267206694902849861568732772948255297797 (-463683091032902257779/100000000000000000000:ℚ) true)
private def leaf_adv350Common_220_10 : ReplayLeaf 59 9 := (decodeReplayLeaf 16 1413422666626516013865748358720697473984872797059512913107426365827277794733394560649614018677277912534362436628986104917879046978712162415143243253951564379382846607034280799469618234329317878950393260519630872389465923676205750623802887857340936 (-567774725007375035517/125000000000000000000:ℚ) true)

private def tree_adv350Common_220 : ChartTree 59 9 :=
  .split 1 false
    (.split 2 true
      (.split 0 true
        (.split 1 true
          (.leaf leaf_adv350Common_220_0)
          (.leaf leaf_adv350Common_220_1))
        (.leaf leaf_adv350Common_220_2))
      (.split 0 true
        (.leaf leaf_adv350Common_220_3)
        (.leaf leaf_adv350Common_220_4)))
    (.split 1 true
      (.split 2 false
        (.leaf leaf_adv350Common_220_5)
        (.leaf leaf_adv350Common_220_6))
      (.split 2 false
        (.split 2 true
          (.leaf leaf_adv350Common_220_7)
          (.leaf leaf_adv350Common_220_8))
        (.split 2 true
          (.leaf leaf_adv350Common_220_9)
          (.leaf leaf_adv350Common_220_10))))

private theorem support_adv350Common_220 : ∀ j, ((model_adv350Common_220.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_220_0_valid : leaf_adv350Common_220_0.Valid model_adv350Common_220 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_220) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false) leaf_adv350Common_220_0 (by decide +kernel)
private theorem leaf_adv350Common_220_1_valid : leaf_adv350Common_220_1.Valid model_adv350Common_220 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_220) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) leaf_adv350Common_220_1 (by decide +kernel)
private theorem leaf_adv350Common_220_2_valid : leaf_adv350Common_220_2.Valid model_adv350Common_220 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_220) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 0 true true) leaf_adv350Common_220_2 (by decide +kernel)
private theorem leaf_adv350Common_220_3_valid : leaf_adv350Common_220_3.Valid model_adv350Common_220 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_220) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 0 true false) leaf_adv350Common_220_3 (by decide +kernel)
private theorem leaf_adv350Common_220_4_valid : leaf_adv350Common_220_4.Valid model_adv350Common_220 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_220) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 0 true true) leaf_adv350Common_220_4 (by decide +kernel)
private theorem leaf_adv350Common_220_5_valid : leaf_adv350Common_220_5.Valid model_adv350Common_220 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_220) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false).bisect 2 false false) leaf_adv350Common_220_5 (by decide +kernel)
private theorem leaf_adv350Common_220_6_valid : leaf_adv350Common_220_6.Valid model_adv350Common_220 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_220) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false).bisect 2 false true) leaf_adv350Common_220_6 (by decide +kernel)
private theorem leaf_adv350Common_220_7_valid : leaf_adv350Common_220_7.Valid model_adv350Common_220 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_220) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 2 true false) leaf_adv350Common_220_7 (by decide +kernel)
private theorem leaf_adv350Common_220_8_valid : leaf_adv350Common_220_8.Valid model_adv350Common_220 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_220) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 2 true true) leaf_adv350Common_220_8 (by decide +kernel)
private theorem leaf_adv350Common_220_9_valid : leaf_adv350Common_220_9.Valid model_adv350Common_220 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_220) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true false) leaf_adv350Common_220_9 (by decide +kernel)
private theorem leaf_adv350Common_220_10_valid : leaf_adv350Common_220_10.Valid model_adv350Common_220 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_220) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true) leaf_adv350Common_220_10 (by decide +kernel)

private theorem valid_adv350Common_220 : tree_adv350Common_220.Valid model_adv350Common_220 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_220_0_valid,leaf_adv350Common_220_1_valid⟩,leaf_adv350Common_220_2_valid⟩,⟨leaf_adv350Common_220_3_valid,leaf_adv350Common_220_4_valid⟩⟩,⟨⟨leaf_adv350Common_220_5_valid,leaf_adv350Common_220_6_valid⟩,⟨⟨leaf_adv350Common_220_7_valid,leaf_adv350Common_220_8_valid⟩,⟨leaf_adv350Common_220_9_valid,leaf_adv350Common_220_10_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350Common_220 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_220.orders model_adv350Common_220.signs := by
    simpa only [model_adv350Common_220,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_220.orders model_adv350Common_220.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_220.orders model_adv350Common_220.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_220.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_220_0_valid
    · exact cap_adv350Common_220_1_valid
    · exact cap_adv350Common_220_2_valid
    · exact cap_adv350Common_220_3_valid
    · exact cap_adv350Common_220_4_valid
    · exact cap_adv350Common_220_5_valid
    · exact cap_adv350Common_220_6_valid
    · exact cap_adv350Common_220_7_valid
    · exact cap_adv350Common_220_8_valid
  have hExtra : model_adv350Common_220.extra.eval (chartPoint p X)≤model_adv350Common_220.extra.bound := by
    simp only [model_adv350Common_220,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_220.signs i (model_adv350Common_220.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_220 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_220,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_220 valid_adv350Common_220
private def model_adv350Common_221 : ChartReplay 64 19 6 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 378670604277362132874875128759087312625808805157454146167711829058061097445169948657605450055354309607838169768454160880404031298949330573631253556498707347928966872794153485500209946938373905210635020106936985207265072164252991253151005904880496117144080000192412678578408143465180857086672806048231165010482502244914570186014082362072972208871403742317491641962985212674461338437283801005570280596097689825342946540252927711623112070007475434604313080448158610234286609085723695915182587316 j.val
  caps := ![cap_adv350Common_220_0,cap_adv350Common_220_2,cap_adv350Common_220_3,cap_adv350Common_220_4,cap_adv350Common_220_5,cap_adv350Common_220_7]
  extra := asRow 0 0

private def leaf_adv350Common_221_0 : ReplayLeaf 19 6 := (decodeReplayLeaf 16 2658095573104668394185924506533108579236857413955817150978889933886044616373842767813088147874677176266335201547298586169508661994834082352414907976091937707507052654848966265418426828576395691933010129729316463548205178710657921382374455775281282 (-575778509152318729749/125000000000000000000:ℚ) true)
private def leaf_adv350Common_221_1 : ReplayLeaf 19 6 := (decodeReplayLeaf 16 3851484233593983133713859902187204963914539624781434446854056194974541778701900328736915015574492705102767973844814844798688893938108312681061524595034504629833527216894269950801184283282333760505831821220885966370971690575741777392167614496874626 (-22180066549912863/5000000000000000:ℚ) true)
private def leaf_adv350Common_221_2 : ReplayLeaf 19 6 := (decodeReplayLeaf 16 3752011054753595343728332380999503614923527036006535515503397452550316382735302671579061465639152748928331356990313129949031964697516653552958919954471173606326974404007056582202244794923522324699757254428580219795870733235845857501095361936195842 (-540180401306451508653/125000000000000000000:ℚ) true)
private def leaf_adv350Common_221_3 : ReplayLeaf 19 6 := (decodeReplayLeaf 16 4024629100130701268150937988978867831622816334886158094818047447841764030879244080466011840743381523976559330267711826773977938083069240964500917491571745238485316386318511884165579298296228574266575530690638348619354884793314762960593170110472322 (-2317717830298647513/500000000000000000:ℚ) true)

private def tree_adv350Common_221 : ChartTree 19 6 :=
  .split 1 false
    (.split 0 true
      (.split 1 true
        (.leaf leaf_adv350Common_221_0)
        (.leaf leaf_adv350Common_221_1))
      (.leaf leaf_adv350Common_221_2))
    (.leaf leaf_adv350Common_221_3)

private theorem support_adv350Common_221 : ∀ j, ((model_adv350Common_221.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_221_0_valid : leaf_adv350Common_221_0.Valid model_adv350Common_221 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_221) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false) leaf_adv350Common_221_0 (by decide +kernel)
private theorem leaf_adv350Common_221_1_valid : leaf_adv350Common_221_1.Valid model_adv350Common_221 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_221) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_adv350Common_221_1 (by decide +kernel)
private theorem leaf_adv350Common_221_2_valid : leaf_adv350Common_221_2.Valid model_adv350Common_221 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_221) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) leaf_adv350Common_221_2 (by decide +kernel)
private theorem leaf_adv350Common_221_3_valid : leaf_adv350Common_221_3.Valid model_adv350Common_221 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_221) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_adv350Common_221_3 (by decide +kernel)

private theorem valid_adv350Common_221 : tree_adv350Common_221.Valid model_adv350Common_221 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350Common_221_0_valid,leaf_adv350Common_221_1_valid⟩,leaf_adv350Common_221_2_valid⟩,leaf_adv350Common_221_3_valid⟩

theorem middlePrimal_replay_adv350Common_221 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_221.orders model_adv350Common_221.signs := by
    simpa only [model_adv350Common_221,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_221.orders model_adv350Common_221.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_221.orders model_adv350Common_221.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_221.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_220_0_valid
    · exact cap_adv350Common_220_2_valid
    · exact cap_adv350Common_220_3_valid
    · exact cap_adv350Common_220_4_valid
    · exact cap_adv350Common_220_5_valid
    · exact cap_adv350Common_220_7_valid
  have hExtra : model_adv350Common_221.extra.eval (chartPoint p X)≤model_adv350Common_221.extra.bound := by
    simp only [model_adv350Common_221,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_221.signs i (model_adv350Common_221.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_221 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_221,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_221 valid_adv350Common_221
private def model_adv350Common_222 : ChartReplay 64 21 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 1312325358610084875789960095133103242492970163990924656103564715670373056141690099035728935421933383044465337466814347123479404081564784084713420939462346582648798787690516134579146838487656591596747293554374970305545315166260104033949496224936253329580970955732908256941986143070235679156629980571200416070315489854214441294569620078863819439447335784248743148033646469278910355957107778797722840458587986624627930492365280649139633283424096990108196508478294374832364598133809447439238603257995921517545263575157463911723891626970440928242186 j.val
  caps := ![cap_adv350Common_220_1,cap_adv350Common_220_0,cap_adv350Common_220_2,cap_adv350Common_220_3,cap_adv350Common_220_4,cap_adv350Common_220_6,cap_adv350Common_220_8]
  extra := asRow 0 0

private def leaf_adv350Common_222_0 : ReplayLeaf 21 7 := (decodeReplayLeaf 16 1500438692159715240079059199411208645233184375662527220976743702405741069876861125224248775102832580703976287276999416889993626861357696654616683495700912979378922138092208476479245127556041261828426984571147427114074121192617709635298064055251074 (-2308201920506799079041/500000000000000000000:ℚ) true)
private def leaf_adv350Common_222_1 : ReplayLeaf 21 7 := (decodeReplayLeaf 16 1965762510928636967621816853694241135278828630589775018817515928202224676372603208478792651403933976582053187558630991372466813100933607842857191966220980577668708992175128151348065471134445058980814221370932099195774082628077922851793899618316418 (-2249748490884567127449/500000000000000000000:ℚ) true)
private def leaf_adv350Common_222_2 : ReplayLeaf 21 7 := (decodeReplayLeaf 16 3174677434649461643241622121520371628684269520555321029143210779560066822774179309988612869624890853732508826328468895144103089302567084203104912336110636120496702837518177147438996708982382113967498931999925371255005491369469478378909876161654914 (-558221773453620347037/125000000000000000000:ℚ) true)
private def leaf_adv350Common_222_3 : ReplayLeaf 21 7 := (decodeReplayLeaf 16 2415473330184559007766338894808575036922454227124047869534795157140951502795512657731303622670592577576566178263189683495622726563655952024225311903293466097849985722010270684159834893877039981069128166347329144801166459081327599358376859972849794 (-70907908787484459573/15625000000000000000:ℚ) true)
private def leaf_adv350Common_222_4 : ReplayLeaf 21 7 := (decodeReplayLeaf 16 2285914539067782496012822986439265378312677274361045623368224434887249746291039063565631730406094629294633577966543333283297330469973203765672594399679627038846796208544447147721303320956542477183109435321187445406121848576240035821893386993254530 (-1159122838138448302281/250000000000000000000:ℚ) true)

private def tree_adv350Common_222 : ChartTree 21 7 :=
  .split 1 false
    (.split 0 true
      (.split 1 true
        (.leaf leaf_adv350Common_222_0)
        (.leaf leaf_adv350Common_222_1))
      (.leaf leaf_adv350Common_222_2))
    (.split 1 true
      (.leaf leaf_adv350Common_222_3)
      (.leaf leaf_adv350Common_222_4))

private theorem support_adv350Common_222 : ∀ j, ((model_adv350Common_222.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_222_0_valid : leaf_adv350Common_222_0.Valid model_adv350Common_222 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_222) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false) leaf_adv350Common_222_0 (by decide +kernel)
private theorem leaf_adv350Common_222_1_valid : leaf_adv350Common_222_1.Valid model_adv350Common_222 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_222) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_adv350Common_222_1 (by decide +kernel)
private theorem leaf_adv350Common_222_2_valid : leaf_adv350Common_222_2.Valid model_adv350Common_222 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_222) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) leaf_adv350Common_222_2 (by decide +kernel)
private theorem leaf_adv350Common_222_3_valid : leaf_adv350Common_222_3.Valid model_adv350Common_222 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_222) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) leaf_adv350Common_222_3 (by decide +kernel)
private theorem leaf_adv350Common_222_4_valid : leaf_adv350Common_222_4.Valid model_adv350Common_222 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_222) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true) leaf_adv350Common_222_4 (by decide +kernel)

private theorem valid_adv350Common_222 : tree_adv350Common_222.Valid model_adv350Common_222 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350Common_222_0_valid,leaf_adv350Common_222_1_valid⟩,leaf_adv350Common_222_2_valid⟩,⟨leaf_adv350Common_222_3_valid,leaf_adv350Common_222_4_valid⟩⟩

theorem middlePrimal_replay_adv350Common_222 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_222.orders model_adv350Common_222.signs := by
    simpa only [model_adv350Common_222,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_222.orders model_adv350Common_222.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_222.orders model_adv350Common_222.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_222.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_220_1_valid
    · exact cap_adv350Common_220_0_valid
    · exact cap_adv350Common_220_2_valid
    · exact cap_adv350Common_220_3_valid
    · exact cap_adv350Common_220_4_valid
    · exact cap_adv350Common_220_6_valid
    · exact cap_adv350Common_220_8_valid
  have hExtra : model_adv350Common_222.extra.eval (chartPoint p X)≤model_adv350Common_222.extra.bound := by
    simp only [model_adv350Common_222,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_222.signs i (model_adv350Common_222.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_222 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_222,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_222 valid_adv350Common_222
private def model_adv350Common_223 : ChartReplay 64 10 3 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 4400067197193553384262907326802327899332764939555122694129362262738483202421063152384492929286765916380230917779344139366913832148210665720650033979451569669037424890515470450016395092966089444170311481298174918493650021227259789584432238974362208194894580378 j.val
  caps := ![cap_adv350Common_220_4,cap_adv350Common_220_5,cap_adv350Common_220_7]
  extra := asRow 0 0

private def leaf_adv350Common_223_0 : ReplayLeaf 10 3 := (decodeReplayLeaf 16 2282132889288672284141602271167440002234079960014811478456118321847713602326230899809952133542634238611282070593066275842347090572605189848435326541389797146494972570655244459326217817798853134352436277708181759648824843791399979203032025460117634 (-289433260993678257093/62500000000000000000:ℚ) true)
private def leaf_adv350Common_223_1 : ReplayLeaf 10 3 := (decodeReplayLeaf 16 3315645719399523159126938244346951145418574966679871700745167776554769652888999856920607192514938035378041829298009485647283760357857942522616460502941008349615637067611080987077427940345768044225442061803675726688623137374595437027331652249972866 (-2273478552695702989983/500000000000000000000:ℚ) true)

private def tree_adv350Common_223 : ChartTree 10 3 :=
  .split 1 false
    (.leaf leaf_adv350Common_223_0)
    (.leaf leaf_adv350Common_223_1)

private theorem support_adv350Common_223 : ∀ j, ((model_adv350Common_223.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_223_0_valid : leaf_adv350Common_223_0.Valid model_adv350Common_223 ((tailRatioRanges (1:ℚ)).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_223) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false false) leaf_adv350Common_223_0 (by decide +kernel)
private theorem leaf_adv350Common_223_1_valid : leaf_adv350Common_223_1.Valid model_adv350Common_223 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_223) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_adv350Common_223_1 (by decide +kernel)

private theorem valid_adv350Common_223 : tree_adv350Common_223.Valid model_adv350Common_223 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv350Common_223_0_valid,leaf_adv350Common_223_1_valid⟩

theorem middlePrimal_replay_adv350Common_223 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_223.orders model_adv350Common_223.signs := by
    simpa only [model_adv350Common_223,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_223.orders model_adv350Common_223.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_223.orders model_adv350Common_223.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_223.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_220_4_valid
    · exact cap_adv350Common_220_5_valid
    · exact cap_adv350Common_220_7_valid
  have hExtra : model_adv350Common_223.extra.eval (chartPoint p X)≤model_adv350Common_223.extra.bound := by
    simp only [model_adv350Common_223,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_223.signs i (model_adv350Common_223.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_223 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_223,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_223 valid_adv350Common_223
private def model_adv350Common_224 : ChartReplay 64 39 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 19270433514499804380568819058555834127072732722467876019836425337037472746584964098588414188447177914279727181274138087978655547219699571744540809975013073150056745256601236309699867937636486000543807593950123424317459472172356515071902411025788352007442505893654042040244858771156497349214604152089123040146249045887510257643053864697294129131783626547276776469149559529284755574621957611988379412545082008503348942263152738334025931125697798233314570946038838268740935475209127119573218297728469131898472734381085906290046216621284448945681383479176781830362880805855534938681727848094695314455135166527519732491307454765242048798374557687796362382537215064138739305702858587866281417540847148346880483209219105841771887625714921266024730318933772464407018893014021601548257972603052652121274271480894725270283707153530624777657807533556705130518291147099590840771005356912942970612450617975478715758843811594159358491717735762525562902061949107819108720206102337042409997328084933280411953559680364100859796 j.val
  caps := ![cap_adv350Common_220_0,cap_adv350Common_220_5,cap_adv350Common_220_6,cap_adv350Common_220_4,cap_adv350Common_220_7,cap_adv350Common_220_3,cap_adv350Common_220_2,cap_adv350Common_220_8]
  extra := asRow 0 0

private def leaf_adv350Common_224_0 : ReplayLeaf 39 8 := (decodeReplayLeaf 16 348401045955689504614857241143268401516053185084052223817579756608900145387432140042097083376491296413520178734264431998860369095715733995893381972497044323973483359691198074600198729122375371423916960622486644197286703017260542154743574702117120 (-14001763782045400413/3125000000000000000:ℚ) true)
private def leaf_adv350Common_224_1 : ReplayLeaf 39 8 := (decodeReplayLeaf 16 975588909469053246506095831082845942736610535490354773914926689526292091077527689461909439231544984503330975014498501914220078037388134005587346646453604826831571559644591067852378156121340396592506393449865537281620130499428769941394725046157570 (-229435941160419293049/50000000000000000000:ℚ) true)
private def leaf_adv350Common_224_2 : ReplayLeaf 39 8 := (decodeReplayLeaf 16 2370007916571800924212567351952599030770097933538281778420279647910902338474070741677945895429940562308785633526934680964822916078257188886276647649473521499962740008258101499192955004549083923294069962418177638517595412806632108406663824558080130 (-45823128138526953/10000000000000000:ℚ) true)
private def leaf_adv350Common_224_3 : ReplayLeaf 39 8 := (decodeReplayLeaf 16 1495055650992527632377554079314440517675028017365489765223699259476612473387182210400838321596013252100173645097532891484677686115482622401707072775442500802795917689565719562250680907181992430901128991603546458024427452949005288828132762972541058 (-1159553389460665800249/250000000000000000000:ℚ) true)
private def leaf_adv350Common_224_4 : ReplayLeaf 39 8 := (decodeReplayLeaf 16 4017529097340909763929664256516681723163943274999042517437077550651581424345216487401394620651812242955098570391413277336039295512932081557208352710940341765831206314009754301483140064080621477129660838638425536666725113580514841274652544751300738 (-1156814533362438837/250000000000000000:ℚ) true)
private def leaf_adv350Common_224_5 : ReplayLeaf 39 8 := (decodeReplayLeaf 16 1982345315837650316951115444676593594462445623886456658721522629909259527603062723291240989938707619869598334626500552501242039026627977697757381101454366275261801253452294171650321700970564591936766869516279362726295789605380315323833147352256641 (-2257387044134542415799/500000000000000000000:ℚ) true)
private def leaf_adv350Common_224_6 : ReplayLeaf 39 8 := (decodeReplayLeaf 16 1645763039666575728052443201181645436607271261639229449892146096424257386106420427825628477924467105125198458862320843570228611145539667329003330404114113878196383892184266533803705734528331469857019886156612863066419456881435885981753929859432711 (-2318172347114780878587/500000000000000000000:ℚ) true)

private def tree_adv350Common_224 : ChartTree 39 8 :=
  .split 0 true
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv350Common_224_0)
          (.leaf leaf_adv350Common_224_1))
        (.split 2 false
          (.leaf leaf_adv350Common_224_2)
          (.leaf leaf_adv350Common_224_3)))
      (.leaf leaf_adv350Common_224_4))
    (.split 0 false
      (.leaf leaf_adv350Common_224_5)
      (.leaf leaf_adv350Common_224_6))

private theorem support_adv350Common_224 : ∀ j, ((model_adv350Common_224.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_224_0_valid : leaf_adv350Common_224_0.Valid model_adv350Common_224 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_224) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_adv350Common_224_0 (by decide +kernel)
private theorem leaf_adv350Common_224_1_valid : leaf_adv350Common_224_1.Valid model_adv350Common_224 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_224) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_adv350Common_224_1 (by decide +kernel)
private theorem leaf_adv350Common_224_2_valid : leaf_adv350Common_224_2.Valid model_adv350Common_224 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_224) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 false false) leaf_adv350Common_224_2 (by decide +kernel)
private theorem leaf_adv350Common_224_3_valid : leaf_adv350Common_224_3.Valid model_adv350Common_224 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_224) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 false true) leaf_adv350Common_224_3 (by decide +kernel)
private theorem leaf_adv350Common_224_4_valid : leaf_adv350Common_224_4.Valid model_adv350Common_224 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_224) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) leaf_adv350Common_224_4 (by decide +kernel)
private theorem leaf_adv350Common_224_5_valid : leaf_adv350Common_224_5.Valid model_adv350Common_224 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_224) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false false) leaf_adv350Common_224_5 (by decide +kernel)
private theorem leaf_adv350Common_224_6_valid : leaf_adv350Common_224_6.Valid model_adv350Common_224 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_224) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true) leaf_adv350Common_224_6 (by decide +kernel)

private theorem valid_adv350Common_224 : tree_adv350Common_224.Valid model_adv350Common_224 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_224_0_valid,leaf_adv350Common_224_1_valid⟩,⟨leaf_adv350Common_224_2_valid,leaf_adv350Common_224_3_valid⟩⟩,leaf_adv350Common_224_4_valid⟩,⟨leaf_adv350Common_224_5_valid,leaf_adv350Common_224_6_valid⟩⟩

theorem middlePrimal_replay_adv350Common_224 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_224.orders model_adv350Common_224.signs := by
    simpa only [model_adv350Common_224,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_224.orders model_adv350Common_224.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_224.orders model_adv350Common_224.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_224.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_220_0_valid
    · exact cap_adv350Common_220_5_valid
    · exact cap_adv350Common_220_6_valid
    · exact cap_adv350Common_220_4_valid
    · exact cap_adv350Common_220_7_valid
    · exact cap_adv350Common_220_3_valid
    · exact cap_adv350Common_220_2_valid
    · exact cap_adv350Common_220_8_valid
  have hExtra : model_adv350Common_224.extra.eval (chartPoint p X)≤model_adv350Common_224.extra.bound := by
    simp only [model_adv350Common_224,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_224.signs i (model_adv350Common_224.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_224 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_224,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_224 valid_adv350Common_224
private def model_adv350Common_225 : ChartReplay 64 15 4 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 7939004547408538956070290551808731422175878284002227642150950451853595241198172431407883811854406109706581433882120809778795290612943320130077149400859338907276894084520615680956012414370225349573195560630237801995658522999185142227094728271152703055692009575819117217906377056640400895128565045194724884968520988478217616167895669121603669244701333248778264952829741008222110500758445820 j.val
  caps := ![cap_adv350Common_220_1,cap_adv350Common_220_0,cap_adv350Common_220_6,cap_adv350Common_220_3]
  extra := asRow 0 0

private def leaf_adv350Common_225_0 : ReplayLeaf 15 4 := (decodeReplayLeaf 16 340116637102258310315524699003337404322769660089758122361930033730105686512520437014320687440466760912616301778029242149053299736767466012971397147954726972749096169774618596340361177780917976022215829264852178637133919858119452784918773961158912 (-577812458261362562367/125000000000000000000:ℚ) true)
private def leaf_adv350Common_225_1 : ReplayLeaf 15 4 := (decodeReplayLeaf 16 2202964752085933217848895186920109323532831457875679800892473255141136033239228852584378427627369330279858755687565843271665988904806226465284349337545285208984885174803724814364173877010610000352884659695260309746851640607613689879832474891387010 (-1134121716117297261573/250000000000000000000:ℚ) true)
private def leaf_adv350Common_225_2 : ReplayLeaf 15 4 := (decodeReplayLeaf 16 3127669105009570740699298654305436589558279858818125845590819744116222162130822443557420391826367356172222085293755692057740337256017162597942047908941349594597897849136505325516506582241688540585355616638178701331926000955650906220533946203369602 (-1124600192044597448001/250000000000000000000:ℚ) true)
private def leaf_adv350Common_225_3 : ReplayLeaf 15 4 := (decodeReplayLeaf 16 2250186432140745178097527894658296032210872437514203780409768563715910860007245316431520542530607690175245336654711764800245510694896665883557588395197153087338839277821400293096519798593045494103078784419628990818357910288507405623537445489647875 (-283774650138118461603/62500000000000000000:ℚ) true)

private def tree_adv350Common_225 : ChartTree 15 4 :=
  .split 0 true
    (.split 1 true
      (.split 1 false
        (.leaf leaf_adv350Common_225_0)
        (.leaf leaf_adv350Common_225_1))
      (.leaf leaf_adv350Common_225_2))
    (.leaf leaf_adv350Common_225_3)

private theorem support_adv350Common_225 : ∀ j, ((model_adv350Common_225.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_225_0_valid : leaf_adv350Common_225_0.Valid model_adv350Common_225 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_225) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false) leaf_adv350Common_225_0 (by decide +kernel)
private theorem leaf_adv350Common_225_1_valid : leaf_adv350Common_225_1.Valid model_adv350Common_225 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_225) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true) leaf_adv350Common_225_1 (by decide +kernel)
private theorem leaf_adv350Common_225_2_valid : leaf_adv350Common_225_2.Valid model_adv350Common_225 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_225) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) leaf_adv350Common_225_2 (by decide +kernel)
private theorem leaf_adv350Common_225_3_valid : leaf_adv350Common_225_3.Valid model_adv350Common_225 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_225) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv350Common_225_3 (by decide +kernel)

private theorem valid_adv350Common_225 : tree_adv350Common_225.Valid model_adv350Common_225 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350Common_225_0_valid,leaf_adv350Common_225_1_valid⟩,leaf_adv350Common_225_2_valid⟩,leaf_adv350Common_225_3_valid⟩

theorem middlePrimal_replay_adv350Common_225 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_225.orders model_adv350Common_225.signs := by
    simpa only [model_adv350Common_225,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_225.orders model_adv350Common_225.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_225.orders model_adv350Common_225.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_225.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_220_1_valid
    · exact cap_adv350Common_220_0_valid
    · exact cap_adv350Common_220_6_valid
    · exact cap_adv350Common_220_3_valid
  have hExtra : model_adv350Common_225.extra.eval (chartPoint p X)≤model_adv350Common_225.extra.bound := by
    simp only [model_adv350Common_225,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_225.signs i (model_adv350Common_225.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_225 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_225,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_225 valid_adv350Common_225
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
    let O : Fin 6 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]]]
    let S : Fin 6 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,true,false]],![![true,true,true],![true,true,false],![false,true,false]],![![true,true,true],![true,true,false],![true,false,true]],![![true,true,true],![true,true,false],![false,false,true]],![![true,true,true],![true,true,false],![true,false,false]],![![true,true,true],![true,true,false],![false,false,false]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350Common_220 p ha hb X h
  · exact middlePrimal_replay_adv350Common_221 p ha hb X h
  · exact middlePrimal_replay_adv350Common_222 p ha hb X h
  · exact middlePrimal_replay_adv350Common_223 p ha hb X h
  · exact middlePrimal_replay_adv350Common_224 p ha hb X h
  · exact middlePrimal_replay_adv350Common_225 p ha hb X h

#print axioms solution
