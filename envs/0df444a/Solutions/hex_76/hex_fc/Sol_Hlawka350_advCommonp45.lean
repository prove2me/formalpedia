-- Prove2me | solution 1 for Hlawka350.advCommonp45
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:37:30.058556+00:00
-- url     : https://prove2.me/submissions/8b676463-6dd2-4108-a9fc-2c5e25d369a1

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
private def cap_adv350Common_206_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_206_0_valid : cap_adv350Common_206_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_206_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_206_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_206_1_valid : cap_adv350Common_206_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_206_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_206_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_206_2_valid : cap_adv350Common_206_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_206_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_206_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_206_3_valid : cap_adv350Common_206_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_206_3) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_206_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_206_4_valid : cap_adv350Common_206_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_206_4) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_206_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_206_5_valid : cap_adv350Common_206_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_206_5) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_206_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_206_6_valid : cap_adv350Common_206_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_206_6) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_206_7 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3653087954713/5000000000000:ℚ),(26085389/100000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_206_7_valid : cap_adv350Common_206_7.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_206_7) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_206_8 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(728401203433/1250000000000:ℚ),(48539511/100000000:ℚ),(33210593/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_206_8_valid : cap_adv350Common_206_8.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_206_8) (p:=(7/2:ℚ)) (caps:=![⟨(456693084027/1250000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_206_9 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3653087954713/5000000000000:ℚ),(746249/2000000:ℚ),(26085389/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_206_9_valid : cap_adv350Common_206_9.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_206_9) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(456693084027/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(456693084027/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_206_10 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(728401203433/1250000000000:ℚ),(33210593/100000000:ℚ),(48539511/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_206_10_valid : cap_adv350Common_206_10.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_206_10) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(456693084027/1250000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(456693084027/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_206 : ChartReplay 64 102 11 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,true,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 2285973556182903918709296277282634529823343973948506615450653302896245591250963211611470802944769136185923517817855658980293669312319182990621589453819599665704280533315763014036958260165330118589519255326789930187209499469785039987781060983323822352902945170720178165031915748475146208981836521134582375489331754277891408015359292049028701359605139494682239279988729221922948978041442624332109690928270229669131646428000345855810772904274933407887005629119409179176843846221445524555986270265884238910029395676391860952039848016173977753450916460976330592930812280107609982782637501508014466125365373243644986513059706937218342462885894248069302725536548846212884719729800052967609693779757332811508714685203405100246894521016166409254245806660686235350651066115561239352532237271243938543571886420535765644570723126292937046189013986974968620162926237979019611913288107142186535262420158806930202777358940220773337816915036952866883107075900239896525351546972112300072680531159720319405655437197790524207690048073855236336162493110711524365838808290577620653343648602292947905729498079272527523797378179674239343329693105822062014999607888470946328874296981938795725104772668685985219891574139196857951387111632884477175305503620261821695072619243417015939666542683195524514243294677397619779687351868477237487843530770138963854904511073003890376801574850612741623677400021565716323195195662137574230573354185806753545283532561073262678934338844934950951716460824831130015080571397483457889779598328586645410891523281328050497089133022862775188695087723625839538688396951312439158463991387650618383935814072063124186734759670912087001689256592416049452971029320297215733198090172153690840309386035897636395929371429651385052504334489288866043891983644715567096734285788129918952797756551853777356956448547915255588518721592541101814375026326720167869925324528224167590304078188174471190070433817005927365749667275389603584842218522499387500101844626737283379224215129893942527174658101452019488711169823678609478790434657477781488004940525540514562975634392347043609766602255668314186217747736767819372541761770247544678870795899570121847449560975659354383503697072859937326361831499751123332972393809188651038100560210880699938010571562482124145237755647612321371083806110479151536949522262930610099025141275493941324569597918556210636181669826040321659065441871022078261033468761400548643313312879204048633327323100590221196075576605184120730105774987923922003375683408734011033199785355635092584696105750993976052451553936344606157737568857444650327810969668123498728122940799560802366072968802308230602390890530872118545361490347457238 j.val
  caps := ![cap_adv350Common_206_0,cap_adv350Common_206_1,cap_adv350Common_206_2,cap_adv350Common_206_3,cap_adv350Common_206_4,cap_adv350Common_206_5,cap_adv350Common_206_6,cap_adv350Common_206_7,cap_adv350Common_206_8,cap_adv350Common_206_9,cap_adv350Common_206_10]
  extra := asRow 0 0

private def leaf_adv350Common_206_0 : ReplayLeaf 102 11 := (decodeReplayLeaf 11 1063666930621897484982405364482424215268544624130748219356840561399150329849503042164473384530839381749990714028343314503341195955791086585868005157619288409575638794496 (-562697435609569339137/125000000000000000000:ℚ) true)
private def leaf_adv350Common_206_1 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 661171634211498687942340660309660833006578147840301774746377087117970932123107625122413084113934052929249119632280288064494610592018660603016636564254857251556294359743667024131717324869214944821752137240075446445826556660255687908327863639789697 (-34800143338408250979/7812500000000000000:ℚ) true)
private def leaf_adv350Common_206_2 : ReplayLeaf 102 11 := (decodeReplayLeaf 15 778455639954552228543312514342878068329482804867894135103633760655412968597462982728316331210261150701402329194531489631510516044856424817108230866539928057969903031451312383160789621034081341825567309805116312923551229591583260931 (-1150996829939150567793/250000000000000000000:ℚ) true)
private def leaf_adv350Common_206_3 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 896771077446423216566937265649604605934901579474877825041486957117314973348991566928043351821919632123883775827501094235301257105313964829522257134218823640027377500889009516018971493167462682057544811886025231699087858426850200430402383698362628 (-2298731243030432081757/500000000000000000000:ℚ) true)
private def leaf_adv350Common_206_4 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 64763481601897004668299331341778666904937000418202591307904806952736237141035448505432845863064419090324079823388211360328765879160827871066827606298766062621577707931513307623788767441775385134786523333244569694361775051317855248497608905420929 (-2247310362440410997013/500000000000000000000:ℚ) true)
private def leaf_adv350Common_206_5 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 2303483480798782905910085876558901104851748746577488682507531204243052535214133497990292721161478214465239493693555398519565918545935076546915040117104982114211148314490728392605958119260413611730275159600266353720330955217853829294578527376605445 (-288809099170141769553/62500000000000000000:ℚ) true)
private def leaf_adv350Common_206_6 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 1682837147819524954413722761341276202241124665483215804396726764396528581885747009677138338233407755242603828390191469621865852787663181539486451451468212912542652562428553788458377680741958947219302779434776659734285067967233932711029032430436613 (-570111629390085290907/125000000000000000000:ℚ) true)
private def leaf_adv350Common_206_7 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 1522379871791901063866676018648050705551434076843849662671557099121258455116838336450182989418627027005227536084627627735387321948680375981897071605379248021410091234697727633395906245318217860426211269618970882505381924873702864660112564796096768 (-2316800264692136407359/500000000000000000000:ℚ) true)
private def leaf_adv350Common_206_8 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 3361220634311796613272340113192425549978097870290116449974077384734394305886324203351185957313886039486688931417402262766821901646873530406372491516704389421549155346672445232841357607800425453790898141642775196625949422276186048583042271750160640 (-144222283243078108299/31250000000000000000:ℚ) true)
private def leaf_adv350Common_206_9 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 3051246053904805063189199212995776349692579964046100025710711855350275265788717329416016919305285777527797983416260859835440659781157991903186368064692923555173921697919511154565201721523235553984324128014914868194923255307204836446980115995230468 (-576448679950589699679/125000000000000000000:ℚ) true)
private def leaf_adv350Common_206_10 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 1295186476579945246031843346435324490314299258884364595507026315832982879522321396971397970288226267036518711830258244124185911814814808551853530914780628128971418946538494084097500216597900008524620897712242073341662095173810939637140067866210564 (-1155109701890740239087/250000000000000000000:ℚ) true)
private def leaf_adv350Common_206_11 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 920755664892177736335803776599321927976728094657164409662144701108949905893476992469191745813299094188250413482054631603718949115256956314502951576750903511149824652757782361972957005768449933797750908684358731694199473368393693524538880629080324 (-230313756206896031469/50000000000000000000:ℚ) true)
private def leaf_adv350Common_206_12 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 1252955076014065799283643525070921174758718453687039888117282321206352936132687971786940113119903488818219208678286891897206158234529725141961443885821477442024519611347640421854548103431542767051921767852458394456420300740835803709662771928989956 (-289275581568593659617/62500000000000000000:ℚ) true)
private def leaf_adv350Common_206_13 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 603389772814858657876878484620364750706907033797401335201325036953339964956122217966432165093073914024755626037626478379759206019298354350047267679893463725792024615891557008667345676904906571597897417624935494924956722091391845588764625144459393 (-457625775962065007829/100000000000000000000:ℚ) true)
private def leaf_adv350Common_206_14 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 601917652347212700363791921088014179239989009761931492100959606593583801037388619697887372458409794540781235056979592533279872061821823146974685347575587869907417421433589589113366561970978327124626259113899800298677298703937222915919481773060226 (-2289675584872071265503/500000000000000000000:ℚ) true)
private def leaf_adv350Common_206_15 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 722768745928726877694833626383933472014350444263168461991210716052511679663685242047487066804303317764894996923924797019190204348326104896129739994671651697352368253051139568286536480428099640261769825992878567564710580239456297852346445612925191 (-1155281626155248894331/250000000000000000000:ℚ) true)
private def leaf_adv350Common_206_16 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 1337983538354570467434757389011206352556110336382948942463947873772158123084886682991358725247663677372364150358109162423612006525094127433733014611211160104607242900808243655521545483337412353086620648566316768308750533331591711930230064063095048 (-1154843063434831107081/250000000000000000000:ℚ) true)
private def leaf_adv350Common_206_17 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 718501867864967903110148458703897997906816327311463079824451179520665453414416872601886378147723231554705607663060124965335561858852901117569728447476857204429479977547882567095425138627672160810024051703984428251367372397604157170314357754589449 (-1151896680944023497777/250000000000000000000:ℚ) true)
private def leaf_adv350Common_206_18 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 1818773608225106390126161866205723479508682218421052109324798104891156748326228380421851149668847908322011867429848012693235457403549577893040064080406041308499034923113834241961286318260927517344323118974527789938972853328203863216739761999937802 (-570291020659273593063/125000000000000000000:ℚ) true)
private def leaf_adv350Common_206_19 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 125052516425299009684499584289539660580472335471404020560461272561831318788556000828014211213531768521139843680603981790282107509262430742273271749852054122510399324662182794493275845040243177547762066510319897958007972264355707263863915127062657 (-2307103932438910606527/500000000000000000000:ℚ) true)
private def leaf_adv350Common_206_20 : ReplayLeaf 102 11 := (decodeReplayLeaf 14 150116062588989786550792515336939117631465087584933975334076101445699076526300741647657344608704553689938750732167012135355297402871458424628789565256904999555965704234346453182648597967387269299729740209778360881281 (-2317120192721306077407/500000000000000000000:ℚ) true)

private def tree_adv350Common_206 : ChartTree 102 11 :=
  .split 1 false
    (.split 0 false
      (.split 1 true
        (.split 0 true
          (.leaf leaf_adv350Common_206_0)
          (.leaf leaf_adv350Common_206_1))
        (.leaf leaf_adv350Common_206_2))
      (.split 0 true
        (.split 1 true
          (.leaf leaf_adv350Common_206_3)
          (.leaf leaf_adv350Common_206_4))
        (.split 1 true
          (.leaf leaf_adv350Common_206_5)
          (.leaf leaf_adv350Common_206_6))))
    (.split 0 true
      (.split 0 false
        (.split 1 true
          (.leaf leaf_adv350Common_206_7)
          (.leaf leaf_adv350Common_206_8))
        (.split 1 true
          (.split 2 true
            (.split 2 false
              (.leaf leaf_adv350Common_206_9)
              (.leaf leaf_adv350Common_206_10))
            (.leaf leaf_adv350Common_206_11))
          (.leaf leaf_adv350Common_206_12)))
      (.split 0 false
        (.split 1 true
          (.leaf leaf_adv350Common_206_13)
          (.leaf leaf_adv350Common_206_14))
        (.split 1 true
          (.split 2 true
            (.split 2 false
              (.split 0 false
                (.leaf leaf_adv350Common_206_15)
                (.leaf leaf_adv350Common_206_16))
              (.split 0 true
                (.leaf leaf_adv350Common_206_17)
                (.leaf leaf_adv350Common_206_18)))
            (.leaf leaf_adv350Common_206_19))
          (.leaf leaf_adv350Common_206_20))))

private theorem support_adv350Common_206 : ∀ j, ((model_adv350Common_206.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_206_0_valid : leaf_adv350Common_206_0.Valid model_adv350Common_206 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_206) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false) leaf_adv350Common_206_0 (by decide +kernel)
private theorem leaf_adv350Common_206_1_valid : leaf_adv350Common_206_1.Valid model_adv350Common_206 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_206) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) leaf_adv350Common_206_1 (by decide +kernel)
private theorem leaf_adv350Common_206_2_valid : leaf_adv350Common_206_2.Valid model_adv350Common_206 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_206) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_adv350Common_206_2 (by decide +kernel)
private theorem leaf_adv350Common_206_3_valid : leaf_adv350Common_206_3.Valid model_adv350Common_206 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_206) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true false) leaf_adv350Common_206_3 (by decide +kernel)
private theorem leaf_adv350Common_206_4_valid : leaf_adv350Common_206_4.Valid model_adv350Common_206 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_206) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true true) leaf_adv350Common_206_4 (by decide +kernel)
private theorem leaf_adv350Common_206_5_valid : leaf_adv350Common_206_5.Valid model_adv350Common_206 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_206) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true false) leaf_adv350Common_206_5 (by decide +kernel)
private theorem leaf_adv350Common_206_6_valid : leaf_adv350Common_206_6.Valid model_adv350Common_206 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_206) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true true) leaf_adv350Common_206_6 (by decide +kernel)
private theorem leaf_adv350Common_206_7_valid : leaf_adv350Common_206_7.Valid model_adv350Common_206 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_206) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true false) leaf_adv350Common_206_7 (by decide +kernel)
private theorem leaf_adv350Common_206_8_valid : leaf_adv350Common_206_8.Valid model_adv350Common_206 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_206) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true true) leaf_adv350Common_206_8 (by decide +kernel)
private theorem leaf_adv350Common_206_9_valid : leaf_adv350Common_206_9.Valid model_adv350Common_206 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_206) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 2 false false) leaf_adv350Common_206_9 (by decide +kernel)
private theorem leaf_adv350Common_206_10_valid : leaf_adv350Common_206_10.Valid model_adv350Common_206 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_206) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 2 false true) leaf_adv350Common_206_10 (by decide +kernel)
private theorem leaf_adv350Common_206_11_valid : leaf_adv350Common_206_11.Valid model_adv350Common_206 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_206) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_adv350Common_206_11 (by decide +kernel)
private theorem leaf_adv350Common_206_12_valid : leaf_adv350Common_206_12.Valid model_adv350Common_206 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_206) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 1 true true) leaf_adv350Common_206_12 (by decide +kernel)
private theorem leaf_adv350Common_206_13_valid : leaf_adv350Common_206_13.Valid model_adv350Common_206 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_206) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false false).bisect 1 true false) leaf_adv350Common_206_13 (by decide +kernel)
private theorem leaf_adv350Common_206_14_valid : leaf_adv350Common_206_14.Valid model_adv350Common_206 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_206) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false false).bisect 1 true true) leaf_adv350Common_206_14 (by decide +kernel)
private theorem leaf_adv350Common_206_15_valid : leaf_adv350Common_206_15.Valid model_adv350Common_206 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_206) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 false false) leaf_adv350Common_206_15 (by decide +kernel)
private theorem leaf_adv350Common_206_16_valid : leaf_adv350Common_206_16.Valid model_adv350Common_206 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_206) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_adv350Common_206_16 (by decide +kernel)
private theorem leaf_adv350Common_206_17_valid : leaf_adv350Common_206_17.Valid model_adv350Common_206 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_206) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 2 false true).bisect 0 true false) leaf_adv350Common_206_17 (by decide +kernel)
private theorem leaf_adv350Common_206_18_valid : leaf_adv350Common_206_18.Valid model_adv350Common_206 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_206) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 2 false true).bisect 0 true true) leaf_adv350Common_206_18 (by decide +kernel)
private theorem leaf_adv350Common_206_19_valid : leaf_adv350Common_206_19.Valid model_adv350Common_206 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_206) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_adv350Common_206_19 (by decide +kernel)
private theorem leaf_adv350Common_206_20_valid : leaf_adv350Common_206_20.Valid model_adv350Common_206 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_206) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true true) leaf_adv350Common_206_20 (by decide +kernel)

private theorem valid_adv350Common_206 : tree_adv350Common_206.Valid model_adv350Common_206 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_206_0_valid,leaf_adv350Common_206_1_valid⟩,leaf_adv350Common_206_2_valid⟩,⟨⟨leaf_adv350Common_206_3_valid,leaf_adv350Common_206_4_valid⟩,⟨leaf_adv350Common_206_5_valid,leaf_adv350Common_206_6_valid⟩⟩⟩,⟨⟨⟨leaf_adv350Common_206_7_valid,leaf_adv350Common_206_8_valid⟩,⟨⟨⟨leaf_adv350Common_206_9_valid,leaf_adv350Common_206_10_valid⟩,leaf_adv350Common_206_11_valid⟩,leaf_adv350Common_206_12_valid⟩⟩,⟨⟨leaf_adv350Common_206_13_valid,leaf_adv350Common_206_14_valid⟩,⟨⟨⟨⟨leaf_adv350Common_206_15_valid,leaf_adv350Common_206_16_valid⟩,⟨leaf_adv350Common_206_17_valid,leaf_adv350Common_206_18_valid⟩⟩,leaf_adv350Common_206_19_valid⟩,leaf_adv350Common_206_20_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350Common_206 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_206.orders model_adv350Common_206.signs := by
    simpa only [model_adv350Common_206,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_206.orders model_adv350Common_206.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_206.orders model_adv350Common_206.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_206.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_206_0_valid
    · exact cap_adv350Common_206_1_valid
    · exact cap_adv350Common_206_2_valid
    · exact cap_adv350Common_206_3_valid
    · exact cap_adv350Common_206_4_valid
    · exact cap_adv350Common_206_5_valid
    · exact cap_adv350Common_206_6_valid
    · exact cap_adv350Common_206_7_valid
    · exact cap_adv350Common_206_8_valid
    · exact cap_adv350Common_206_9_valid
    · exact cap_adv350Common_206_10_valid
  have hExtra : model_adv350Common_206.extra.eval (chartPoint p X)≤model_adv350Common_206.extra.bound := by
    simp only [model_adv350Common_206,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_206.signs i (model_adv350Common_206.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_206 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_206,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_206 valid_adv350Common_206
private def model_adv350Common_207 : ChartReplay 64 90 11 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 42548487155751767290215646032184796656242789523433083648109700725684587342544792766426101619371283564828099871127268811301437108643587419367277281115005278545380330763356870411085720829665490782704093226446333142247180599741242265903223524294641056767312823402124860413940033024762251240702533896933580347463993452927470399560643470229033859804482560934530235293834696213748226798850546232220577898748009913726262500846320037151926309816679796589736366439174271713630099984630546446160961926716872999811047600104612372770893912570716646810119758394574969030461289447303295538891824402550249374769717318535165066520482657065116878169055351381053603665981152978766723216096753554250027285043693546156608817811028008185411322405663766390871047175888333353429705655302574535585886720204764214103767715635282848235431426084390144150936027742422739379712997464222676158514689700137153581810120261621599003913400504504269055636836418740197027645879365261054125013400982182635737711295512608003310299803242894726082384383269791657384754651193710735683921802493370010224108418946666256528667503850168120705688103003779827177195726284287293829547782423120887193793518776000685728087648821567973698570918641239636069242155621084646814154449583682294126966044719237098289574030244040592410601458092145706339301025078964418567735970262466364279002137590271997570708144739109827016329721803668569349478802741689384163283524827540247968831825160697640508538747678924280050324825880814222370580975404731423213415821319030609287976423243650502926159261397825008078702263744516481683942408850033229682682334785753188392248970369664891501239546918032971371539144487996728286799093636252751642587779495050018230271940148483603372950984124529234307899536969022268756431296174720573087309505270022194872381746507904686145432430612053664151042083288836691280234677006877032652244547304529679712426002787715191579902044493104875842237775527564765655816436069611206404082426205666312751666418442868397557966995660513480106071780972256106494399147285132869454869146841680779297135695513681817007957916950352998142753144577562379477244180793001884790045354784642993398027002033754334622145047039683109295555875392117883762387768935690392726041666551857312210643435496090671007921135583564914761638350670311789706201033851720453899962522648134684685273714080 j.val
  caps := ![cap_adv350Common_206_0,cap_adv350Common_206_3,cap_adv350Common_206_1,cap_adv350Common_206_2,cap_adv350Common_206_4,cap_adv350Common_206_5,cap_adv350Common_206_6,cap_adv350Common_206_7,cap_adv350Common_206_8,cap_adv350Common_206_9,cap_adv350Common_206_10]
  extra := asRow 0 0

private def leaf_adv350Common_207_0 : ReplayLeaf 90 11 := (decodeReplayLeaf 16 533319906883401613237011716938236405646375836174197064223838711666396463045688128028071416820184556819143079004393399265358589988184297992008867512777748784468181893909522929597293908079903308794389558577406567074415332945248226501719190444015872 (-288497344897873175493/62500000000000000000:ℚ) true)
private def leaf_adv350Common_207_1 : ReplayLeaf 90 11 := (decodeReplayLeaf 16 554210639820025993903534558268548175884344618115003990436684237330543709010715040139913956182848968001132198182270629469868973729180764344390613893487832387481756710519326265770421279286503157648913407984207340459148701859866519575688079541751937 (-571181608174003579881/125000000000000000000:ℚ) true)
private def leaf_adv350Common_207_2 : ReplayLeaf 90 11 := (decodeReplayLeaf 16 1039942151183158924569421502104496750264784525034595777240407931515193712235452994250394063168094515501243761709735288324322889640473347311846633846718119659612410562132448732427215743349070147270630484043689739236885525751107343915141488325001476 (-9203531205396063/2000000000000000:ℚ) true)
private def leaf_adv350Common_207_3 : ReplayLeaf 90 11 := (decodeReplayLeaf 16 2589522181521696727305981446070878664109817703203270939728569556871850097860732260848307117813160488941435037241251566522767248780360116966346662640896868358021446857271780100313026598322576752408477587298073007010157840373622855591227882285924613 (-22567708176342249/5000000000000000:ℚ) true)
private def leaf_adv350Common_207_4 : ReplayLeaf 90 11 := (decodeReplayLeaf 16 1780503815687229661265288532934656713487164739128211782244909686251138776853968268737459319925346297774628606974057874614984678085189467244299885520320451708167277901691512994091587697431900590072489601550305597560211618436962695222559494649250053 (-1109665694381490590313/250000000000000000000:ℚ) true)
private def leaf_adv350Common_207_5 : ReplayLeaf 90 11 := (decodeReplayLeaf 16 2055268831477066216020928289851590971070210295749049094774498125799639597345624186575102304050707092548369518283174741842189861498672695778552383607280409020438806265111060397546536147264670407859963186169060279732569331912443517537320622353383680 (-2312244524054923422657/500000000000000000000:ℚ) true)
private def leaf_adv350Common_207_6 : ReplayLeaf 90 11 := (decodeReplayLeaf 16 705105123602165168285810502482243723913262330514936988969804423643935703372387274412852829271642557199919069398014152419951886680356485814278920380710097628212204574762590224770469563794423130858176291532914075677036895591215850625344770177155201 (-228240032184869840313/50000000000000000000:ℚ) true)
private def leaf_adv350Common_207_7 : ReplayLeaf 90 11 := (decodeReplayLeaf 16 2710468372449673826129069637060531128536779383967743025424640057115126116154202100953205565317766195154808996824921654031834655665099851260631109867897200203130922062139287036076434253645982822210808802012022766420994792968760960144932734088872192 (-2252120584389175397547/500000000000000000000:ℚ) true)
private def leaf_adv350Common_207_8 : ReplayLeaf 90 11 := (decodeReplayLeaf 16 2133285694312878059250825470233595279645489149975337187608658488910356230683135262667156351119720819414862758577674415888437615065847021230550514355350406493753886271982582639245575571360328507792354256068655957695365042669670104643039276182532225 (-44923626100473267/10000000000000000:ℚ) true)
private def leaf_adv350Common_207_9 : ReplayLeaf 90 11 := (decodeReplayLeaf 16 2999914532735515162133394286579834062711919657494803590485579334693567352532893646349089548492668334944414906218620243540654987589975015998692846985587697811594283586299136829931778016726727576452207817124494902728729215279721666510994004787417219 (-229723755891159439689/50000000000000000000:ℚ) true)
private def leaf_adv350Common_207_10 : ReplayLeaf 90 11 := (decodeReplayLeaf 16 1184453626055561334910779379774584080147509001587147459178394689094453970512827896581597635149579301514661018553979435150933498998127408865929292795866819646352157947071678224927350300542484910120712686096160254487782869273538296964512711194128644 (-577028395795557487077/125000000000000000000:ℚ) true)
private def leaf_adv350Common_207_11 : ReplayLeaf 90 11 := (decodeReplayLeaf 16 1711727388274163460795509019914327144793599087230315082365077830022195381486037513730420974932880805073966219278987895574637743336713641132231776293253443139054984649377512106252582317088550619804930762318783810683703196555123723383231135546630275 (-546132316821107387871/125000000000000000000:ℚ) true)
private def leaf_adv350Common_207_12 : ReplayLeaf 90 11 := (decodeReplayLeaf 16 1589301393033783002687589714237716610173907174608128660644236368406833835347938113020239457696819886173152545104356263857429646261034334561919521670927499119332939144961249064771135739024717294843798557643105734161399916793976838959372506090750212 (-285537032687212482201/62500000000000000000:ℚ) true)
private def leaf_adv350Common_207_13 : ReplayLeaf 90 11 := (decodeReplayLeaf 16 1005889773586353816449830637130741161088980670076898549791155628882899135508698131484721257554291580291918586262586964296162781505495978914173240109009891860382110393412643491110199467314917660332961156164962992727867955413626450153587997574951175 (-1154359377662612224971/250000000000000000000:ℚ) true)
private def leaf_adv350Common_207_14 : ReplayLeaf 90 11 := (decodeReplayLeaf 16 1473658148959004742304524669112822640739348645235866663286465337402621624771400686849969597294171915743926176003529331271924917217051113784623356412381726098178164947282334361660940281804951715552768011064490656272073895776503007975996978666754312 (-7162339414379777349/1562500000000000000:ℚ) true)
private def leaf_adv350Common_207_15 : ReplayLeaf 90 11 := (decodeReplayLeaf 16 805619476430543326891547455153241861979994100661011806649751727367586483090908917401417410149068496436189314792990833668005424437747166650496558027754644647898716421062461243333883555332368841645913048423718079786521827772406538983770798024757513 (-17996777043439287453/3906250000000000000:ℚ) true)
private def leaf_adv350Common_207_16 : ReplayLeaf 90 11 := (decodeReplayLeaf 16 2272187884372139887210458486528145709606066097870462538118675129383987375421547318045225624603551295205847719037652837053647993711108979356925277474347200954647240779056536531792782630460837508118867882588577844405801432458162195383393641206743306 (-1138607120409442338969/250000000000000000000:ℚ) true)
private def leaf_adv350Common_207_17 : ReplayLeaf 90 11 := (decodeReplayLeaf 16 2250915798313203911438889494485759161867231188332133444267076271723769058948805602013089677056943069036528154409485238617321488118911399847884353520249512304679936263074107305827181366453420987375832302938199554151500421564175427737211906959704325 (-277422357375300147/62500000000000000:ℚ) true)
private def leaf_adv350Common_207_18 : ReplayLeaf 90 11 := (decodeReplayLeaf 11 675972092715680425855487194271049851889256063960871916192652487336990353320126736239465347884584955384531650210442331518998527951261227378874509217539074626622745313541 (-71681672627298381657/15625000000000000000:ℚ) true)

private def tree_adv350Common_207 : ChartTree 90 11 :=
  .split 1 false
    (.split 0 false
      (.split 0 true
        (.leaf leaf_adv350Common_207_0)
        (.leaf leaf_adv350Common_207_1))
      (.split 0 true
        (.leaf leaf_adv350Common_207_2)
        (.split 1 true
          (.leaf leaf_adv350Common_207_3)
          (.leaf leaf_adv350Common_207_4))))
    (.split 0 false
      (.split 1 true
        (.split 0 true
          (.leaf leaf_adv350Common_207_5)
          (.leaf leaf_adv350Common_207_6))
        (.split 0 true
          (.leaf leaf_adv350Common_207_7)
          (.leaf leaf_adv350Common_207_8)))
      (.split 0 true
        (.split 1 true
          (.split 2 true
            (.split 2 false
              (.leaf leaf_adv350Common_207_9)
              (.leaf leaf_adv350Common_207_10))
            (.leaf leaf_adv350Common_207_11))
          (.leaf leaf_adv350Common_207_12))
        (.split 1 true
          (.split 2 true
            (.split 2 false
              (.split 0 false
                (.leaf leaf_adv350Common_207_13)
                (.leaf leaf_adv350Common_207_14))
              (.split 0 true
                (.leaf leaf_adv350Common_207_15)
                (.leaf leaf_adv350Common_207_16)))
            (.leaf leaf_adv350Common_207_17))
          (.leaf leaf_adv350Common_207_18))))

private theorem support_adv350Common_207 : ∀ j, ((model_adv350Common_207.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_207_0_valid : leaf_adv350Common_207_0.Valid model_adv350Common_207 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_207) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true false) leaf_adv350Common_207_0 (by decide +kernel)
private theorem leaf_adv350Common_207_1_valid : leaf_adv350Common_207_1.Valid model_adv350Common_207 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_207) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true true) leaf_adv350Common_207_1 (by decide +kernel)
private theorem leaf_adv350Common_207_2_valid : leaf_adv350Common_207_2.Valid model_adv350Common_207 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_207) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false) leaf_adv350Common_207_2 (by decide +kernel)
private theorem leaf_adv350Common_207_3_valid : leaf_adv350Common_207_3.Valid model_adv350Common_207 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_207) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true false) leaf_adv350Common_207_3 (by decide +kernel)
private theorem leaf_adv350Common_207_4_valid : leaf_adv350Common_207_4.Valid model_adv350Common_207 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_207) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true true) leaf_adv350Common_207_4 (by decide +kernel)
private theorem leaf_adv350Common_207_5_valid : leaf_adv350Common_207_5.Valid model_adv350Common_207 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_207) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true false) leaf_adv350Common_207_5 (by decide +kernel)
private theorem leaf_adv350Common_207_6_valid : leaf_adv350Common_207_6.Valid model_adv350Common_207 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_207) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true true) leaf_adv350Common_207_6 (by decide +kernel)
private theorem leaf_adv350Common_207_7_valid : leaf_adv350Common_207_7.Valid model_adv350Common_207 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_207) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false) leaf_adv350Common_207_7 (by decide +kernel)
private theorem leaf_adv350Common_207_8_valid : leaf_adv350Common_207_8.Valid model_adv350Common_207 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_207) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true true) leaf_adv350Common_207_8 (by decide +kernel)
private theorem leaf_adv350Common_207_9_valid : leaf_adv350Common_207_9.Valid model_adv350Common_207 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_207) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false) leaf_adv350Common_207_9 (by decide +kernel)
private theorem leaf_adv350Common_207_10_valid : leaf_adv350Common_207_10.Valid model_adv350Common_207 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_207) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false true) leaf_adv350Common_207_10 (by decide +kernel)
private theorem leaf_adv350Common_207_11_valid : leaf_adv350Common_207_11.Valid model_adv350Common_207 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_207) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true) leaf_adv350Common_207_11 (by decide +kernel)
private theorem leaf_adv350Common_207_12_valid : leaf_adv350Common_207_12.Valid model_adv350Common_207 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_207) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true) leaf_adv350Common_207_12 (by decide +kernel)
private theorem leaf_adv350Common_207_13_valid : leaf_adv350Common_207_13.Valid model_adv350Common_207 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_207) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 false false) leaf_adv350Common_207_13 (by decide +kernel)
private theorem leaf_adv350Common_207_14_valid : leaf_adv350Common_207_14.Valid model_adv350Common_207 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_207) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_adv350Common_207_14 (by decide +kernel)
private theorem leaf_adv350Common_207_15_valid : leaf_adv350Common_207_15.Valid model_adv350Common_207 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_207) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 2 false true).bisect 0 true false) leaf_adv350Common_207_15 (by decide +kernel)
private theorem leaf_adv350Common_207_16_valid : leaf_adv350Common_207_16.Valid model_adv350Common_207 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_207) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 2 false true).bisect 0 true true) leaf_adv350Common_207_16 (by decide +kernel)
private theorem leaf_adv350Common_207_17_valid : leaf_adv350Common_207_17.Valid model_adv350Common_207 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_207) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true) leaf_adv350Common_207_17 (by decide +kernel)
private theorem leaf_adv350Common_207_18_valid : leaf_adv350Common_207_18.Valid model_adv350Common_207 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_207) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true) leaf_adv350Common_207_18 (by decide +kernel)

private theorem valid_adv350Common_207 : tree_adv350Common_207.Valid model_adv350Common_207 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350Common_207_0_valid,leaf_adv350Common_207_1_valid⟩,⟨leaf_adv350Common_207_2_valid,⟨leaf_adv350Common_207_3_valid,leaf_adv350Common_207_4_valid⟩⟩⟩,⟨⟨⟨leaf_adv350Common_207_5_valid,leaf_adv350Common_207_6_valid⟩,⟨leaf_adv350Common_207_7_valid,leaf_adv350Common_207_8_valid⟩⟩,⟨⟨⟨⟨leaf_adv350Common_207_9_valid,leaf_adv350Common_207_10_valid⟩,leaf_adv350Common_207_11_valid⟩,leaf_adv350Common_207_12_valid⟩,⟨⟨⟨⟨leaf_adv350Common_207_13_valid,leaf_adv350Common_207_14_valid⟩,⟨leaf_adv350Common_207_15_valid,leaf_adv350Common_207_16_valid⟩⟩,leaf_adv350Common_207_17_valid⟩,leaf_adv350Common_207_18_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350Common_207 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_207.orders model_adv350Common_207.signs := by
    simpa only [model_adv350Common_207,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_207.orders model_adv350Common_207.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_207.orders model_adv350Common_207.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_207.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_206_0_valid
    · exact cap_adv350Common_206_3_valid
    · exact cap_adv350Common_206_1_valid
    · exact cap_adv350Common_206_2_valid
    · exact cap_adv350Common_206_4_valid
    · exact cap_adv350Common_206_5_valid
    · exact cap_adv350Common_206_6_valid
    · exact cap_adv350Common_206_7_valid
    · exact cap_adv350Common_206_8_valid
    · exact cap_adv350Common_206_9_valid
    · exact cap_adv350Common_206_10_valid
  have hExtra : model_adv350Common_207.extra.eval (chartPoint p X)≤model_adv350Common_207.extra.bound := by
    simp only [model_adv350Common_207,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_207.signs i (model_adv350Common_207.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_207 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_207,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_207 valid_adv350Common_207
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
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![true,false,true]],![![true,true,true],![true,true,true],![false,false,true]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350Common_206 p ha hb X h
  · exact middlePrimal_replay_adv350Common_207 p ha hb X h

#print axioms solution
