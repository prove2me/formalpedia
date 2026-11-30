-- Prove2me | solution 1 for Hlawka330.advB1Span2p90
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:07:24.521745+00:00
-- url     : https://prove2.me/submissions/517142d0-3832-4039-8557-d7095072a47a

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B1Span2N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10110856949009, 10110856949012), (10222072544842, 10222072544845), (10333645175571, 10333645175574),
  (10445573248784, 10445573248787), (10557855191201, 10557855191204), (10670489448300, 10670489448303), (10783474483958, 10783474483961),
  (10896808780095, 10896808780098), (11010490836334, 11010490836337), (11124519169663, 11124519169666), (11238892314114, 11238892314117),
  (11353608820441, 11353608820444), (11468667255814, 11468667255817), (11584066203516, 11584066203519), (11699804262653, 11699804262656),
  (11815880047862, 11815880047865), (11932292189037, 11932292189040), (12049039331054, 12049039331057), (12166120133507, 12166120133510),
  (12283533270446, 12283533270449), (12401277430131, 12401277430134), (12519351314776, 12519351314779), (12637753640317, 12637753640320),
  (12756483136172, 12756483136175), (12875538545011, 12875538545014), (12994918622537, 12994918622540), (13114622137260, 13114622137263),
  (13234647870290, 13234647870293), (13354994615122, 13354994615125), (13475661177439, 13475661177442), (13596646374905, 13596646374908),
  (13717949036974, 13717949036977), (13839568004700, 13839568004703), (13961502130549, 13961502130552), (14083750278217, 14083750278220),
  (14206311322453, 14206311322456), (14329184148882, 14329184148885), (14452367653838, 14452367653841), (14575860744194, 14575860744197),
  (14699662337201, 14699662337204), (14823771360327, 14823771360330), (14948186751101, 14948186751104), (15072907456961, 15072907456964),
  (15197932435100, 15197932435103), (15323260652325, 15323260652328), (15448891084911, 15448891084914), (15574822718457, 15574822718460),
  (15701054547753, 15701054547756), (15827585576642, 15827585576645), (15954414817891, 15954414817894), (16081541293056, 16081541293059),
  (16208964032359, 16208964032362), (16336682074564, 16336682074567), (16464694466851, 16464694466854), (16593000264700, 16593000264703),
  (16721598531773, 16721598531776), (16850488339798, 16850488339801), (16979668768456, 16979668768459), (17109138905273, 17109138905276),
  (17238897845507, 17238897845510), (17368944692047, 17368944692050), (17499278555305, 17499278555308), (17629898553113, 17629898553116),
  (17760803810627, 17760803810630), (17891993460222, 17891993460225), (18023466641400, 18023466641403), (18155222500695, 18155222500698),
  (18287260191577, 18287260191580), (18419578874362, 18419578874365), (18552177716121, 18552177716124), (18685055890595, 18685055890598),
  (18818212578104, 18818212578107), (18951646965465, 18951646965468), (19085358245907, 19085358245910), (19219345618989, 19219345618992),
  (19353608290521, 19353608290524), (19488145472482, 19488145472485), (19622956382945, 19622956382948), (19758040245997, 19758040246000),
  (19893396291668, 19893396291671), (20029023755855, 20029023755858), (20164921880248, 20164921880251), (20301089912260, 20301089912263),
  (20437527104961, 20437527104964), (20574232716999, 20574232717002), (20711206012543, 20711206012546), (20848446261210, 20848446261213),
  (20985952738001, 20985952738004), (21123724723236, 21123724723239), (21261761502492, 21261761502495), (21400062366541, 21400062366544),
  (21538626611285, 21538626611288), (21677453537699, 21677453537702), (21816542451773, 21816542451776), (21955892664449, 21955892664452),
  (22095503491567, 22095503491570), (22235374253808, 22235374253811), (22375504276636, 22375504276639), (22515892890248, 22515892890251),
  (22656539429515, 22656539429518), (22797443233931, 22797443233934), (22938603647563, 22938603647566), (23080020018997, 23080020019000),
  (23221691701286, 23221691701289), (23363618051905, 23363618051908), (23505798432697, 23505798432700), (23648232209829, 23648232209832),
  (23790918753741, 23790918753744), (23933857439101, 23933857439104), (24077047644757, 24077047644760), (24220488753694, 24220488753697),
  (24364180152990, 24364180152993), (24508121233767, 24508121233770), (24652311391153, 24652311391156), (24796750024236, 24796750024239),
  (24941436536023, 24941436536026), (25086370333397, 25086370333400), (25231550827080, 25231550827083), (25376977431589, 25376977431592),
  (25522649565195, 25522649565198), (25668566649889, 25668566649892), (25814728111340, 25814728111343), (25961133378857, 25961133378860),
  (26107781885352, 26107781885355), (26254673067302, 26254673067305), (26401806364716, 26401806364719), (26549181221096, 26549181221099),
  (26696797083399, 26696797083402)
]

def supportGridAdverse375BLower330B1Span2N128 : PowerGrid 128 := ⟨fun i => gridExponentsAdverse375BLower330B1Span2N128[i.val]!⟩

theorem supportGridValidAdverse375BLower330B1Span2N128 : supportGridAdverse375BLower330B1Span2N128.Valid (17/12:ℚ) (17/12:ℚ) := by
  refine ⟨?_, by decide +kernel⟩
  intro i
  fin_cases i <;> decide +kernel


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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (67/20 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2298713939301/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1582397958219/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12298713939301/10000000000000 : ℝ) ^ (67/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12298713939301/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(67/20:ℚ)) ⟨12298713939301, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (173513898719/125000000000 : ℝ) ^ (67/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(173513898719/125000000000:ℚ)) (y:=(3:ℚ)) (p:=(67/20:ℚ)) ⟨173513898719, 125000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (67/20 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(7609/6250:ℚ),(273273/125000:ℚ),(720403/1000000:ℚ),(2298713939301/10000000000000:ℚ),(1582397958219/10000000000000:ℚ)⟩
private def cap_adv330B1Span2p90_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p90_0_0_valid : cap_adv330B1Span2p90_0_0.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p90_0_0) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p90_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(354013/6250000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p90_0_1_valid : cap_adv330B1Span2p90_0_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p90_0_1) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p90_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(40310071/100000000:ℚ),(10962581/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p90_0_2_valid : cap_adv330B1Span2p90_0_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p90_0_2) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p90_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(40310071/100000000:ℚ),(83119/1562500:ℚ)⟩⟩

private theorem cap_adv330B1Span2p90_0_3_valid : cap_adv330B1Span2p90_0_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p90_0_3) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p90_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3348060216633/5000000000000:ℚ),(9632677/25000000:ℚ),(9632677/25000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p90_0_4_valid : cap_adv330B1Span2p90_0_4.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p90_0_4) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B1Span2p90_0 : ChartReplay 128 17 5 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 24468227254800292769899752978918653241011773267738819483435429565117101051272407582072746167465812976828472808033533086015814488407500015467937173495980395715342721827568296610508264829836238231383462257433340172534855762250135943489267072778783546885429980499592430781611722760078009400161687717956212828565600829936093925181485358038071647383143655023762146876732318669680956025262058996054506667251182202342597746296744912525944217299284 j.val
  caps := ![cap_adv330B1Span2p90_0_0,cap_adv330B1Span2p90_0_1,cap_adv330B1Span2p90_0_2,cap_adv330B1Span2p90_0_3,cap_adv330B1Span2p90_0_4]
  extra := asRow 0 0

private def leaf_adv330B1Span2p90_0_0 : ReplayLeaf 17 5 := (decodeReplayLeaf 16 3319030231615906183115469981544078979858507127094954681790112090963974650923746817850441260745885833476379745734632855150334534912800131974793872191652354000992589599762312568645842541226580073907963075842521932863448873158619328891933379288588417 (-203734937777369949/50000000000000000:ℚ) true)
private def leaf_adv330B1Span2p90_0_1 : ReplayLeaf 17 5 := (decodeReplayLeaf 16 3067013615908604278001035623207649781016842674997444375370345365508638265360957636393181882835778328043787050092511022607737460035453485284817225961493062533271857485601790118431884048039733146354676400766107188016418959178702418113699058694357122 (-2110850691165570939969/500000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p90_0_2 : ReplayLeaf 17 5 := (decodeReplayLeaf 16 2336699283053575414949963607281573635737887987562188126894807481438689090255612168153190775756099852805280090099570393790382829996789710237896939790817745230829105153351324178847398557616525227876735294196874790836723447975532610291726828821721218 (-1016634611685619497291/250000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p90_0_3 : ReplayLeaf 17 5 := (decodeReplayLeaf 16 1833515363930430113637534204312652784379646824414036119573214275507947450095845483086742454078587667853224864293472490883256722920905046236958078926992900548324943085855624488869667940494628705974279200452303357863977771682135035227877216011899009 (-1667461327953672549/390625000000000000:ℚ) true)

private def tree_adv330B1Span2p90_0 : ChartTree 17 5 :=
  .split 1 false
    (.leaf leaf_adv330B1Span2p90_0_0)
    (.split 2 false
      (.leaf leaf_adv330B1Span2p90_0_1)
      (.split 2 true
        (.leaf leaf_adv330B1Span2p90_0_2)
        (.leaf leaf_adv330B1Span2p90_0_3)))

private theorem support_adv330B1Span2p90_0 : ∀ j, ((model_adv330B1Span2p90_0.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_adv330B1Span2p90_0_0_valid : leaf_adv330B1Span2p90_0_0.Valid model_adv330B1Span2p90_0 ((tailRatioRanges (1:ℚ)).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p90_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false false) leaf_adv330B1Span2p90_0_0 (by decide +kernel)
private theorem leaf_adv330B1Span2p90_0_1_valid : leaf_adv330B1Span2p90_0_1.Valid model_adv330B1Span2p90_0 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p90_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false) leaf_adv330B1Span2p90_0_1 (by decide +kernel)
private theorem leaf_adv330B1Span2p90_0_2_valid : leaf_adv330B1Span2p90_0_2.Valid model_adv330B1Span2p90_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p90_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false) leaf_adv330B1Span2p90_0_2 (by decide +kernel)
private theorem leaf_adv330B1Span2p90_0_3_valid : leaf_adv330B1Span2p90_0_3.Valid model_adv330B1Span2p90_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p90_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true) leaf_adv330B1Span2p90_0_3 (by decide +kernel)

private theorem valid_adv330B1Span2p90_0 : tree_adv330B1Span2p90_0.Valid model_adv330B1Span2p90_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv330B1Span2p90_0_0_valid,⟨leaf_adv330B1Span2p90_0_1_valid,⟨leaf_adv330B1Span2p90_0_2_valid,leaf_adv330B1Span2p90_0_3_valid⟩⟩⟩

theorem middlePrimal_replay_adv330B1Span2p90_0 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![false,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B1Span2p90_0.orders model_adv330B1Span2p90_0.signs := by
    simpa only [model_adv330B1Span2p90_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B1Span2p90_0.orders model_adv330B1Span2p90_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B1Span2p90_0.orders model_adv330B1Span2p90_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B1Span2p90_0.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B1Span2p90_0_0_valid
    · exact cap_adv330B1Span2p90_0_1_valid
    · exact cap_adv330B1Span2p90_0_2_valid
    · exact cap_adv330B1Span2p90_0_3_valid
    · exact cap_adv330B1Span2p90_0_4_valid
  have hExtra : model_adv330B1Span2p90_0.extra.eval (chartPoint p X)≤model_adv330B1Span2p90_0.extra.bound := by
    simp only [model_adv330B1Span2p90_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B1Span2p90_0.signs i (model_adv330B1Span2p90_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B1Span2p90_0 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_adv330B1Span2p90_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B1Span2p90_0 valid_adv330B1Span2p90_0

private def model_adv330B1Span2p90_1 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 175204799074349348629481728734763096114915306955247861677685154885204325707968 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B1Span2p90_1_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 15 655722546832199311737264494705528578653440600486451462935604262800344053444639323282360700045920423964805194260562977898089236636612084392077098390589908707503744154405746611143298059172539788058627288044131561206193316374740238336 (-1055521172757026206203/250000000000000000000:ℚ) true)

private def tree_adv330B1Span2p90_1 : ChartTree 3 0 :=
  .leaf leaf_adv330B1Span2p90_1_0

private theorem support_adv330B1Span2p90_1 : ∀ j, ((model_adv330B1Span2p90_1.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_adv330B1Span2p90_1_0_valid : leaf_adv330B1Span2p90_1_0.Valid model_adv330B1Span2p90_1 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p90_1) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B1Span2p90_1_0 (by decide +kernel)

private theorem valid_adv330B1Span2p90_1 : tree_adv330B1Span2p90_1.Valid model_adv330B1Span2p90_1 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B1Span2p90_1_0_valid

theorem middlePrimal_replay_adv330B1Span2p90_1 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![false,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B1Span2p90_1.orders model_adv330B1Span2p90_1.signs := by
    simpa only [model_adv330B1Span2p90_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B1Span2p90_1.orders model_adv330B1Span2p90_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B1Span2p90_1.orders model_adv330B1Span2p90_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B1Span2p90_1.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B1Span2p90_1.extra.eval (chartPoint p X)≤model_adv330B1Span2p90_1.extra.bound := by
    simp only [model_adv330B1Span2p90_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B1Span2p90_1.signs i (model_adv330B1Span2p90_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B1Span2p90_1 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_adv330B1Span2p90_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B1Span2p90_1 valid_adv330B1Span2p90_1

private def model_adv330B1Span2p90_2 : ChartReplay 128 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 140019208324501458503755751049657613149984818168100601967159978838232533884508389217058458339700523157 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B1Span2p90_2_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 2675302749005753896324466099696266254237435435279617907967988892103360812122619430825173474514172273067582078596465235317380627658809718349549358187024416644368526339190131684185735794984481212579717039751377793949006784179950564995635071936241664 (-537458376963414849027/125000000000000000000:ℚ) true)

private def tree_adv330B1Span2p90_2 : ChartTree 4 0 :=
  .leaf leaf_adv330B1Span2p90_2_0

private theorem support_adv330B1Span2p90_2 : ∀ j, ((model_adv330B1Span2p90_2.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_adv330B1Span2p90_2_0_valid : leaf_adv330B1Span2p90_2_0.Valid model_adv330B1Span2p90_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p90_2) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B1Span2p90_2_0 (by decide +kernel)

private theorem valid_adv330B1Span2p90_2 : tree_adv330B1Span2p90_2.Valid model_adv330B1Span2p90_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B1Span2p90_2_0_valid

theorem middlePrimal_replay_adv330B1Span2p90_2 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B1Span2p90_2.orders model_adv330B1Span2p90_2.signs := by
    simpa only [model_adv330B1Span2p90_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B1Span2p90_2.orders model_adv330B1Span2p90_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B1Span2p90_2.orders model_adv330B1Span2p90_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B1Span2p90_2.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B1Span2p90_2.extra.eval (chartPoint p X)≤model_adv330B1Span2p90_2.extra.bound := by
    simp only [model_adv330B1Span2p90_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B1Span2p90_2.signs i (model_adv330B1Span2p90_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B1Span2p90_2 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_adv330B1Span2p90_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B1Span2p90_2 valid_adv330B1Span2p90_2

private def model_adv330B1Span2p90_3 : ChartReplay 128 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 43373655391231105843640977 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B1Span2p90_3_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 15 774412025147830820367843102597102037250142741051559063264108080533288743777559901996424650453926924627846280150372737239216749413239912699657265673735254653464787784022670004725623366815778349294165908375719227660484999620835180578 (-125529727351668146883/31250000000000000000:ℚ) true)

private def tree_adv330B1Span2p90_3 : ChartTree 1 0 :=
  .leaf leaf_adv330B1Span2p90_3_0

private theorem support_adv330B1Span2p90_3 : ∀ j, ((model_adv330B1Span2p90_3.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_adv330B1Span2p90_3_0_valid : leaf_adv330B1Span2p90_3_0.Valid model_adv330B1Span2p90_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p90_3) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B1Span2p90_3_0 (by decide +kernel)

private theorem valid_adv330B1Span2p90_3 : tree_adv330B1Span2p90_3.Valid model_adv330B1Span2p90_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B1Span2p90_3_0_valid

theorem middlePrimal_replay_adv330B1Span2p90_3 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B1Span2p90_3.orders model_adv330B1Span2p90_3.signs := by
    simpa only [model_adv330B1Span2p90_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B1Span2p90_3.orders model_adv330B1Span2p90_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B1Span2p90_3.orders model_adv330B1Span2p90_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B1Span2p90_3.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B1Span2p90_3.extra.eval (chartPoint p X)≤model_adv330B1Span2p90_3.extra.bound := by
    simp only [model_adv330B1Span2p90_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B1Span2p90_3.signs i (model_adv330B1Span2p90_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B1Span2p90_3 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_adv330B1Span2p90_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B1Span2p90_3 valid_adv330B1Span2p90_3

private def model_adv330B1Span2p90_4 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 3571492116280126489962890441498661520066512496287208 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B1Span2p90_4_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 14 165780487575510938504531988947563280016223097623302423634557757597308089054490506918575257010544957573472709674536791351298266256604537718283070583346077292867021456642646398571719784367526609511324883868389882712107 (-242045868847886853/62500000000000000:ℚ) true)

private def tree_adv330B1Span2p90_4 : ChartTree 2 0 :=
  .leaf leaf_adv330B1Span2p90_4_0

private theorem support_adv330B1Span2p90_4 : ∀ j, ((model_adv330B1Span2p90_4.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_adv330B1Span2p90_4_0_valid : leaf_adv330B1Span2p90_4_0.Valid model_adv330B1Span2p90_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p90_4) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B1Span2p90_4_0 (by decide +kernel)

private theorem valid_adv330B1Span2p90_4 : tree_adv330B1Span2p90_4.Valid model_adv330B1Span2p90_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B1Span2p90_4_0_valid

theorem middlePrimal_replay_adv330B1Span2p90_4 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B1Span2p90_4.orders model_adv330B1Span2p90_4.signs := by
    simpa only [model_adv330B1Span2p90_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B1Span2p90_4.orders model_adv330B1Span2p90_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B1Span2p90_4.orders model_adv330B1Span2p90_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B1Span2p90_4.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B1Span2p90_4.extra.eval (chartPoint p X)≤model_adv330B1Span2p90_4.extra.bound := by
    simp only [model_adv330B1Span2p90_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B1Span2p90_4.signs i (model_adv330B1Span2p90_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B1Span2p90_4 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_adv330B1Span2p90_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B1Span2p90_4 valid_adv330B1Span2p90_4

private def model_adv330B1Span2p90_5 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 70064661289333648898185302919544583103069138663737875002223893308415105945272 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B1Span2p90_5_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3292612444028503135158959065925473640767322724060033777970719849115361109064929859934443765177943741820934437909246351609213526122374530768604232377785311990859382703692562259422643775849670896998810565770067180637832996319376789163889734164189218 (-993451274337301158069/250000000000000000000:ℚ) true)

private def tree_adv330B1Span2p90_5 : ChartTree 3 0 :=
  .leaf leaf_adv330B1Span2p90_5_0

private theorem support_adv330B1Span2p90_5 : ∀ j, ((model_adv330B1Span2p90_5.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_adv330B1Span2p90_5_0_valid : leaf_adv330B1Span2p90_5_0.Valid model_adv330B1Span2p90_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p90_5) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B1Span2p90_5_0 (by decide +kernel)

private theorem valid_adv330B1Span2p90_5 : tree_adv330B1Span2p90_5.Valid model_adv330B1Span2p90_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B1Span2p90_5_0_valid

theorem middlePrimal_replay_adv330B1Span2p90_5 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B1Span2p90_5.orders model_adv330B1Span2p90_5.signs := by
    simpa only [model_adv330B1Span2p90_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B1Span2p90_5.orders model_adv330B1Span2p90_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B1Span2p90_5.orders model_adv330B1Span2p90_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B1Span2p90_5.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B1Span2p90_5.extra.eval (chartPoint p X)≤model_adv330B1Span2p90_5.extra.bound := by
    simp only [model_adv330B1Span2p90_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B1Span2p90_5.signs i (model_adv330B1Span2p90_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B1Span2p90_5 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_adv330B1Span2p90_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B1Span2p90_5 valid_adv330B1Span2p90_5

private def model_adv330B1Span2p90_6 : ChartReplay 128 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 24712265498477112072192483366140268538612431801892325129458684076930983598605629229402468305193930244435 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B1Span2p90_6_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 2706819405739005926959659579533925941864765693653047749892872435440116341186073205001107398500835010519221490061351204365566204314026237481959692597551971273666309869511653859538292419610448580512621287911705410138398234854604345358397947341295650 (-265415902054644483837/62500000000000000000:ℚ) true)

private def tree_adv330B1Span2p90_6 : ChartTree 4 0 :=
  .leaf leaf_adv330B1Span2p90_6_0

private theorem support_adv330B1Span2p90_6 : ∀ j, ((model_adv330B1Span2p90_6.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_adv330B1Span2p90_6_0_valid : leaf_adv330B1Span2p90_6_0.Valid model_adv330B1Span2p90_6 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p90_6) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B1Span2p90_6_0 (by decide +kernel)

private theorem valid_adv330B1Span2p90_6 : tree_adv330B1Span2p90_6.Valid model_adv330B1Span2p90_6 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B1Span2p90_6_0_valid

theorem middlePrimal_replay_adv330B1Span2p90_6 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B1Span2p90_6.orders model_adv330B1Span2p90_6.signs := by
    simpa only [model_adv330B1Span2p90_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B1Span2p90_6.orders model_adv330B1Span2p90_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B1Span2p90_6.orders model_adv330B1Span2p90_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B1Span2p90_6.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B1Span2p90_6.extra.eval (chartPoint p X)≤model_adv330B1Span2p90_6.extra.bound := by
    simp only [model_adv330B1Span2p90_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B1Span2p90_6.signs i (model_adv330B1Span2p90_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B1Span2p90_6 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_adv330B1Span2p90_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B1Span2p90_6 valid_adv330B1Span2p90_6
private def model_adv330B1Span2p90_7 : ChartReplay 128 19 5 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 481719113423201418030531940253156136476841411187958428238673613105962764507434629864984949734778756973904050982890527021245620365179630651945874810727268521504319951498772830545958952296752982557927715835680511065182451441448052775386920112448207553962526308640875219229480379911343419394598666775573681292112210169227837210562930978541859119277151191605447970742205313372081606785995936230127371995109383881964754312252279109096889008528077808924494713156783688533966813135203305108197856328 j.val
  caps := ![cap_adv330B1Span2p90_0_0,cap_adv330B1Span2p90_0_1,cap_adv330B1Span2p90_0_2,cap_adv330B1Span2p90_0_3,cap_adv330B1Span2p90_0_4]
  extra := asRow 0 0

private def leaf_adv330B1Span2p90_7_0 : ReplayLeaf 19 5 := (decodeReplayLeaf 16 3524000280788053501778086104908190186357601934245141561401240866720612384452728784190809089482442701196865987471708384786421772143114008687529964455419343980598606045699146343130690045606133321868710320430332354298384522790407293006696203011833985 (-2115878188073854921059/500000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p90_7_1 : ReplayLeaf 19 5 := (decodeReplayLeaf 16 3559278869773361398501330706815005773381113883492874192949890835410093516359107124051490721717397516835624743520214250627276044567572931769652409739986508872075454009919873766341297788842653959568763148584383316146419799398942571908746756942614657 (-2049730310321747371407/500000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p90_7_2 : ReplayLeaf 19 5 := (decodeReplayLeaf 16 2388433281406524911417184785498822094520935208423499919505346027561136393682381938684965802795117882411273139884018259427773890100744969779979092498955830610686648728778055221538287132571421685334843548962166426736856345064587104248244830418714754 (-2142480996988599857811/500000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p90_7_3 : ReplayLeaf 19 5 := (decodeReplayLeaf 16 2268078694430946658219576546845414252765667786681839276212968112985614463026801557763529587030368742183263121271898456306695573233993311919647326315316459200380750577221403869339735845172963974936861554411525755745055640556993192729695580754047105 (-521628622965504007797/125000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p90_7_4 : ReplayLeaf 19 5 := (decodeReplayLeaf 16 1447039331155222849305722983922957429077785882182159839456599060177994657893320568913641836886478863489460699328021302676128996295073415066182646815158903173304908308452797891884784759931963397312388903903208515774375845296524474033538544771993730 (-10755039941498970621/2500000000000000000:ℚ) true)

private def tree_adv330B1Span2p90_7 : ChartTree 19 5 :=
  .split 2 false
    (.leaf leaf_adv330B1Span2p90_7_0)
    (.split 1 false
      (.leaf leaf_adv330B1Span2p90_7_1)
      (.split 2 true
        (.leaf leaf_adv330B1Span2p90_7_2)
        (.split 1 true
          (.leaf leaf_adv330B1Span2p90_7_3)
          (.leaf leaf_adv330B1Span2p90_7_4))))

private theorem support_adv330B1Span2p90_7 : ∀ j, ((model_adv330B1Span2p90_7.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_adv330B1Span2p90_7_0_valid : leaf_adv330B1Span2p90_7_0.Valid model_adv330B1Span2p90_7 ((tailRatioRanges (1:ℚ)).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p90_7) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false false) leaf_adv330B1Span2p90_7_0 (by decide +kernel)
private theorem leaf_adv330B1Span2p90_7_1_valid : leaf_adv330B1Span2p90_7_1.Valid model_adv330B1Span2p90_7 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p90_7) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) leaf_adv330B1Span2p90_7_1 (by decide +kernel)
private theorem leaf_adv330B1Span2p90_7_2_valid : leaf_adv330B1Span2p90_7_2.Valid model_adv330B1Span2p90_7 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p90_7) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false) leaf_adv330B1Span2p90_7_2 (by decide +kernel)
private theorem leaf_adv330B1Span2p90_7_3_valid : leaf_adv330B1Span2p90_7_3.Valid model_adv330B1Span2p90_7 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p90_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false) leaf_adv330B1Span2p90_7_3 (by decide +kernel)
private theorem leaf_adv330B1Span2p90_7_4_valid : leaf_adv330B1Span2p90_7_4.Valid model_adv330B1Span2p90_7 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p90_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true) leaf_adv330B1Span2p90_7_4 (by decide +kernel)

private theorem valid_adv330B1Span2p90_7 : tree_adv330B1Span2p90_7.Valid model_adv330B1Span2p90_7 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv330B1Span2p90_7_0_valid,⟨leaf_adv330B1Span2p90_7_1_valid,⟨leaf_adv330B1Span2p90_7_2_valid,⟨leaf_adv330B1Span2p90_7_3_valid,leaf_adv330B1Span2p90_7_4_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv330B1Span2p90_7 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B1Span2p90_7.orders model_adv330B1Span2p90_7.signs := by
    simpa only [model_adv330B1Span2p90_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B1Span2p90_7.orders model_adv330B1Span2p90_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B1Span2p90_7.orders model_adv330B1Span2p90_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B1Span2p90_7.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B1Span2p90_0_0_valid
    · exact cap_adv330B1Span2p90_0_1_valid
    · exact cap_adv330B1Span2p90_0_2_valid
    · exact cap_adv330B1Span2p90_0_3_valid
    · exact cap_adv330B1Span2p90_0_4_valid
  have hExtra : model_adv330B1Span2p90_7.extra.eval (chartPoint p X)≤model_adv330B1Span2p90_7.extra.bound := by
    simp only [model_adv330B1Span2p90_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B1Span2p90_7.signs i (model_adv330B1Span2p90_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B1Span2p90_7 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_adv330B1Span2p90_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B1Span2p90_7 valid_adv330B1Span2p90_7

private def model_adv330B1Span2p90_8 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 3517520727275816221064706842091839194331713589649812 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B1Span2p90_8_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 3365912389920200137510028920918348856161395105365127011421018953998947030033357286373821228452412804808404991664986288589190586405326664481092621202828680854307716895103036276697121517925212259664110711229358039832383188252424978651041773017595938 (-210631659467912964351/50000000000000000000:ℚ) true)

private def tree_adv330B1Span2p90_8 : ChartTree 2 0 :=
  .leaf leaf_adv330B1Span2p90_8_0

private theorem support_adv330B1Span2p90_8 : ∀ j, ((model_adv330B1Span2p90_8.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_adv330B1Span2p90_8_0_valid : leaf_adv330B1Span2p90_8_0.Valid model_adv330B1Span2p90_8 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p90_8) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B1Span2p90_8_0 (by decide +kernel)

private theorem valid_adv330B1Span2p90_8 : tree_adv330B1Span2p90_8.Valid model_adv330B1Span2p90_8 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B1Span2p90_8_0_valid

theorem middlePrimal_replay_adv330B1Span2p90_8 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B1Span2p90_8.orders model_adv330B1Span2p90_8.signs := by
    simpa only [model_adv330B1Span2p90_8,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B1Span2p90_8.orders model_adv330B1Span2p90_8.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B1Span2p90_8.orders model_adv330B1Span2p90_8.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B1Span2p90_8.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B1Span2p90_8.extra.eval (chartPoint p X)≤model_adv330B1Span2p90_8.extra.bound := by
    simp only [model_adv330B1Span2p90_8,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B1Span2p90_8.signs i (model_adv330B1Span2p90_8.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B1Span2p90_8 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_adv330B1Span2p90_8,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B1Span2p90_8 valid_adv330B1Span2p90_8

private def model_adv330B1Span2p90_9 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 2196250693023391989346889071260676574158355023914220 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B1Span2p90_9_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 779533680720613704771510759933449005445279114503033255234882054146196563838588826830682580474804745376821456634397970874236012245567752164174928185930793607821913988345444126014793393867374121912308498219925422904063430565639229474 (-10108794483062517/2500000000000000:ℚ) true)

private def tree_adv330B1Span2p90_9 : ChartTree 2 0 :=
  .leaf leaf_adv330B1Span2p90_9_0

private theorem support_adv330B1Span2p90_9 : ∀ j, ((model_adv330B1Span2p90_9.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_adv330B1Span2p90_9_0_valid : leaf_adv330B1Span2p90_9_0.Valid model_adv330B1Span2p90_9 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p90_9) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B1Span2p90_9_0 (by decide +kernel)

private theorem valid_adv330B1Span2p90_9 : tree_adv330B1Span2p90_9.Valid model_adv330B1Span2p90_9 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B1Span2p90_9_0_valid

theorem middlePrimal_replay_adv330B1Span2p90_9 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B1Span2p90_9.orders model_adv330B1Span2p90_9.signs := by
    simpa only [model_adv330B1Span2p90_9,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B1Span2p90_9.orders model_adv330B1Span2p90_9.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B1Span2p90_9.orders model_adv330B1Span2p90_9.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B1Span2p90_9.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B1Span2p90_9.extra.eval (chartPoint p X)≤model_adv330B1Span2p90_9.extra.bound := by
    simp only [model_adv330B1Span2p90_9,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B1Span2p90_9.signs i (model_adv330B1Span2p90_9.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B1Span2p90_9 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_adv330B1Span2p90_9,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B1Span2p90_9 valid_adv330B1Span2p90_9

private def model_adv330B1Span2p90_10 : ChartReplay 128 7 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 5389895531410613825286627817181266624505055448708837467990263262803205056785687336288738593402191233625928246938001935356148803131936907477100983746424214631682952048404907016362688 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B1Span2p90_10_0 : ReplayLeaf 7 0 := (decodeReplayLeaf 16 2525527319536426551702315665557304481632654780438065239149091527288979857598525762534748721773036412974230032352136522989479567402724564350467057912611504757929934313744934494263655839610892348282066456106078897789306186364453864080012289601511424 (-107540460413876067/25000000000000000:ℚ) true)

private def tree_adv330B1Span2p90_10 : ChartTree 7 0 :=
  .leaf leaf_adv330B1Span2p90_10_0

private theorem support_adv330B1Span2p90_10 : ∀ j, ((model_adv330B1Span2p90_10.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_adv330B1Span2p90_10_0_valid : leaf_adv330B1Span2p90_10_0.Valid model_adv330B1Span2p90_10 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p90_10) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B1Span2p90_10_0 (by decide +kernel)

private theorem valid_adv330B1Span2p90_10 : tree_adv330B1Span2p90_10.Valid model_adv330B1Span2p90_10 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B1Span2p90_10_0_valid

theorem middlePrimal_replay_adv330B1Span2p90_10 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B1Span2p90_10.orders model_adv330B1Span2p90_10.signs := by
    simpa only [model_adv330B1Span2p90_10,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B1Span2p90_10.orders model_adv330B1Span2p90_10.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B1Span2p90_10.orders model_adv330B1Span2p90_10.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B1Span2p90_10.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B1Span2p90_10.extra.eval (chartPoint p X)≤model_adv330B1Span2p90_10.extra.bound := by
    simp only [model_adv330B1Span2p90_10,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B1Span2p90_10.signs i (model_adv330B1Span2p90_10.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B1Span2p90_10 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_adv330B1Span2p90_10,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B1Span2p90_10 valid_adv330B1Span2p90_10

private def model_adv330B1Span2p90_11 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 2269569710408156140320232708358246703402234870246604 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B1Span2p90_11_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 629687776168605258912817880098339622645736948262642293825196216426979219493095235101215146503866844170370950867715335229682704851043157061086146773733346885881652652731752293830669997955391041352885563761832571288177052227033083904 (-267026098449388614387/62500000000000000000:ℚ) true)

private def tree_adv330B1Span2p90_11 : ChartTree 2 0 :=
  .leaf leaf_adv330B1Span2p90_11_0

private theorem support_adv330B1Span2p90_11 : ∀ j, ((model_adv330B1Span2p90_11.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_adv330B1Span2p90_11_0_valid : leaf_adv330B1Span2p90_11_0.Valid model_adv330B1Span2p90_11 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p90_11) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B1Span2p90_11_0 (by decide +kernel)

private theorem valid_adv330B1Span2p90_11 : tree_adv330B1Span2p90_11.Valid model_adv330B1Span2p90_11 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B1Span2p90_11_0_valid

theorem middlePrimal_replay_adv330B1Span2p90_11 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B1Span2p90_11.orders model_adv330B1Span2p90_11.signs := by
    simpa only [model_adv330B1Span2p90_11,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B1Span2p90_11.orders model_adv330B1Span2p90_11.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B1Span2p90_11.orders model_adv330B1Span2p90_11.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B1Span2p90_11.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B1Span2p90_11.extra.eval (chartPoint p X)≤model_adv330B1Span2p90_11.extra.bound := by
    simp only [model_adv330B1Span2p90_11,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B1Span2p90_11.signs i (model_adv330B1Span2p90_11.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B1Span2p90_11 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_adv330B1Span2p90_11,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B1Span2p90_11 valid_adv330B1Span2p90_11

private def model_adv330B1Span2p90_12 : ChartReplay 128 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 10938038244674690101022706438593936145171752109336389889325335717507706188811931806710767680783105814192 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B1Span2p90_12_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 3605367169703103153519194178127782494463063424020677293354691193878227758046843488214249141073456239656845120909629764816477348150262053606379656777004035029457786717560710770005758392554358705316478117787057445777381279060408004669967073975816226 (-129766987101094282617/31250000000000000000:ℚ) true)

private def tree_adv330B1Span2p90_12 : ChartTree 4 0 :=
  .leaf leaf_adv330B1Span2p90_12_0

private theorem support_adv330B1Span2p90_12 : ∀ j, ((model_adv330B1Span2p90_12.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_adv330B1Span2p90_12_0_valid : leaf_adv330B1Span2p90_12_0.Valid model_adv330B1Span2p90_12 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p90_12) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B1Span2p90_12_0 (by decide +kernel)

private theorem valid_adv330B1Span2p90_12 : tree_adv330B1Span2p90_12.Valid model_adv330B1Span2p90_12 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B1Span2p90_12_0_valid

theorem middlePrimal_replay_adv330B1Span2p90_12 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B1Span2p90_12.orders model_adv330B1Span2p90_12.signs := by
    simpa only [model_adv330B1Span2p90_12,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B1Span2p90_12.orders model_adv330B1Span2p90_12.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B1Span2p90_12.orders model_adv330B1Span2p90_12.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B1Span2p90_12.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B1Span2p90_12.extra.eval (chartPoint p X)≤model_adv330B1Span2p90_12.extra.bound := by
    simp only [model_adv330B1Span2p90_12,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B1Span2p90_12.signs i (model_adv330B1Span2p90_12.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B1Span2p90_12 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_adv330B1Span2p90_12,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B1Span2p90_12 valid_adv330B1Span2p90_12

private def model_adv330B1Span2p90_13 : ChartReplay 128 5 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 846289718394848610443460024949933058119215792047401102835388228039595092411488023392694536185783571831510374520940289076658627816 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B1Span2p90_13_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 16 3633918669815165065791296812428634376394121984817498162056794128396357458236630540270533170402769297288898742152187740799705642917795200865577352132211491349588565028974446780712406854536805825890568064593528098764043548642497365329499687215214626 (-26158927019222507319/6250000000000000000:ℚ) true)

private def tree_adv330B1Span2p90_13 : ChartTree 5 0 :=
  .leaf leaf_adv330B1Span2p90_13_0

private theorem support_adv330B1Span2p90_13 : ∀ j, ((model_adv330B1Span2p90_13.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_adv330B1Span2p90_13_0_valid : leaf_adv330B1Span2p90_13_0.Valid model_adv330B1Span2p90_13 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p90_13) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B1Span2p90_13_0 (by decide +kernel)

private theorem valid_adv330B1Span2p90_13 : tree_adv330B1Span2p90_13.Valid model_adv330B1Span2p90_13 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B1Span2p90_13_0_valid

theorem middlePrimal_replay_adv330B1Span2p90_13 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B1Span2p90_13.orders model_adv330B1Span2p90_13.signs := by
    simpa only [model_adv330B1Span2p90_13,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B1Span2p90_13.orders model_adv330B1Span2p90_13.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B1Span2p90_13.orders model_adv330B1Span2p90_13.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B1Span2p90_13.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B1Span2p90_13.extra.eval (chartPoint p X)≤model_adv330B1Span2p90_13.extra.bound := by
    simp only [model_adv330B1Span2p90_13,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B1Span2p90_13.signs i (model_adv330B1Span2p90_13.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B1Span2p90_13 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_adv330B1Span2p90_13,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B1Span2p90_13 valid_adv330B1Span2p90_13

private def model_adv330B1Span2p90_14 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 905564522556740830087476088823431468942376252458612 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B1Span2p90_14_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 3390205920019034569005911198297947508166673698406038916855061596215285278161126283658118700853727836627419905630306427662500920193087342081358963232806106082007124542309474451714099737822261088816189951483644575484462968578010217729823604378066978 (-1952363967168559610133/500000000000000000000:ℚ) true)

private def tree_adv330B1Span2p90_14 : ChartTree 2 0 :=
  .leaf leaf_adv330B1Span2p90_14_0

private theorem support_adv330B1Span2p90_14 : ∀ j, ((model_adv330B1Span2p90_14.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_adv330B1Span2p90_14_0_valid : leaf_adv330B1Span2p90_14_0.Valid model_adv330B1Span2p90_14 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p90_14) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B1Span2p90_14_0 (by decide +kernel)

private theorem valid_adv330B1Span2p90_14 : tree_adv330B1Span2p90_14.Valid model_adv330B1Span2p90_14 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B1Span2p90_14_0_valid

theorem middlePrimal_replay_adv330B1Span2p90_14 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B1Span2p90_14.orders model_adv330B1Span2p90_14.signs := by
    simpa only [model_adv330B1Span2p90_14,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B1Span2p90_14.orders model_adv330B1Span2p90_14.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B1Span2p90_14.orders model_adv330B1Span2p90_14.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B1Span2p90_14.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B1Span2p90_14.extra.eval (chartPoint p X)≤model_adv330B1Span2p90_14.extra.bound := by
    simp only [model_adv330B1Span2p90_14,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B1Span2p90_14.signs i (model_adv330B1Span2p90_14.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B1Span2p90_14 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_adv330B1Span2p90_14,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B1Span2p90_14 valid_adv330B1Span2p90_14

private def model_adv330B1Span2p90_15 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 905564522556740830087476088823431468942376252458612 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B1Span2p90_15_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 3380498150553496983566116213759946832456223396207188047002888085965604824428327506893548635295383684195197540357614807195320024534996476536810816397043307146556355839461738473973568458408790856206504235989804873904384618901650320486790691370369058 (-389354687069348685261/100000000000000000000:ℚ) true)

private def tree_adv330B1Span2p90_15 : ChartTree 2 0 :=
  .leaf leaf_adv330B1Span2p90_15_0

private theorem support_adv330B1Span2p90_15 : ∀ j, ((model_adv330B1Span2p90_15.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_adv330B1Span2p90_15_0_valid : leaf_adv330B1Span2p90_15_0.Valid model_adv330B1Span2p90_15 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p90_15) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B1Span2p90_15_0 (by decide +kernel)

private theorem valid_adv330B1Span2p90_15 : tree_adv330B1Span2p90_15.Valid model_adv330B1Span2p90_15 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B1Span2p90_15_0_valid

theorem middlePrimal_replay_adv330B1Span2p90_15 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B1Span2p90_15.orders model_adv330B1Span2p90_15.signs := by
    simpa only [model_adv330B1Span2p90_15,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B1Span2p90_15.orders model_adv330B1Span2p90_15.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B1Span2p90_15.orders model_adv330B1Span2p90_15.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B1Span2p90_15.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B1Span2p90_15.extra.eval (chartPoint p X)≤model_adv330B1Span2p90_15.extra.bound := by
    simp only [model_adv330B1Span2p90_15,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B1Span2p90_15.signs i (model_adv330B1Span2p90_15.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B1Span2p90_15 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_adv330B1Span2p90_15,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B1Span2p90_15 valid_adv330B1Span2p90_15

private def model_adv330B1Span2p90_16 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 68763526818517928252071876997259411569742630076298772197674997904081861907508 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B1Span2p90_16_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3473328267921265509140679272088728308703463112263714747069320320454536607455615833707908897764505952661809653983743368054687807774087922410242685707263912797081212120933824389364404574237782235425338996362055983106624823153627113603518149291933730 (-125056668851602630143/31250000000000000000:ℚ) true)

private def tree_adv330B1Span2p90_16 : ChartTree 3 0 :=
  .leaf leaf_adv330B1Span2p90_16_0

private theorem support_adv330B1Span2p90_16 : ∀ j, ((model_adv330B1Span2p90_16.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_adv330B1Span2p90_16_0_valid : leaf_adv330B1Span2p90_16_0.Valid model_adv330B1Span2p90_16 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p90_16) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B1Span2p90_16_0 (by decide +kernel)

private theorem valid_adv330B1Span2p90_16 : tree_adv330B1Span2p90_16.Valid model_adv330B1Span2p90_16 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B1Span2p90_16_0_valid

theorem middlePrimal_replay_adv330B1Span2p90_16 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B1Span2p90_16.orders model_adv330B1Span2p90_16.signs := by
    simpa only [model_adv330B1Span2p90_16,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B1Span2p90_16.orders model_adv330B1Span2p90_16.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B1Span2p90_16.orders model_adv330B1Span2p90_16.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B1Span2p90_16.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B1Span2p90_16.extra.eval (chartPoint p X)≤model_adv330B1Span2p90_16.extra.bound := by
    simp only [model_adv330B1Span2p90_16,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B1Span2p90_16.signs i (model_adv330B1Span2p90_16.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B1Span2p90_16 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_adv330B1Span2p90_16,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B1Span2p90_16 valid_adv330B1Span2p90_16

private def model_adv330B1Span2p90_17 : ChartReplay 128 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 7224136124760926951724303414973930294407082874277155850714350148211254472192997312892215270291060895708 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B1Span2p90_17_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 2723743738012253211633879850394339782688942585727086949203054188619636929669062520968777869004492595268492935912774810349625686404758325662707400194053568061180508813174703037772264402309238958438453948511930333721950113466404249302973143058505728 (-20974866804692530521/5000000000000000000:ℚ) true)

private def tree_adv330B1Span2p90_17 : ChartTree 4 0 :=
  .leaf leaf_adv330B1Span2p90_17_0

private theorem support_adv330B1Span2p90_17 : ∀ j, ((model_adv330B1Span2p90_17.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_adv330B1Span2p90_17_0_valid : leaf_adv330B1Span2p90_17_0.Valid model_adv330B1Span2p90_17 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p90_17) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B1Span2p90_17_0 (by decide +kernel)

private theorem valid_adv330B1Span2p90_17 : tree_adv330B1Span2p90_17.Valid model_adv330B1Span2p90_17 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B1Span2p90_17_0_valid

theorem middlePrimal_replay_adv330B1Span2p90_17 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B1Span2p90_17.orders model_adv330B1Span2p90_17.signs := by
    simpa only [model_adv330B1Span2p90_17,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B1Span2p90_17.orders model_adv330B1Span2p90_17.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B1Span2p90_17.orders model_adv330B1Span2p90_17.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B1Span2p90_17.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B1Span2p90_17.extra.eval (chartPoint p X)≤model_adv330B1Span2p90_17.extra.bound := by
    simp only [model_adv330B1Span2p90_17,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B1Span2p90_17.signs i (model_adv330B1Span2p90_17.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B1Span2p90_17 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_adv330B1Span2p90_17,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B1Span2p90_17 valid_adv330B1Span2p90_17

private def model_adv330B1Span2p90_18 : ChartReplay 128 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 5327824790349138435534608282608699551318886143765840266567975940592728618090992310539634630524680195108 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B1Span2p90_18_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 2685530154752291370944436635747646046646805953450162649463619525078249193810106699616730616343964132349932420583264911716775789912182126172029728027843893685698929214771255117898237434100330934839505814957531212687417347940451832268727750738317312 (-134011651069894487499/31250000000000000000:ℚ) true)

private def tree_adv330B1Span2p90_18 : ChartTree 4 0 :=
  .leaf leaf_adv330B1Span2p90_18_0

private theorem support_adv330B1Span2p90_18 : ∀ j, ((model_adv330B1Span2p90_18.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_adv330B1Span2p90_18_0_valid : leaf_adv330B1Span2p90_18_0.Valid model_adv330B1Span2p90_18 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p90_18) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B1Span2p90_18_0 (by decide +kernel)

private theorem valid_adv330B1Span2p90_18 : tree_adv330B1Span2p90_18.Valid model_adv330B1Span2p90_18 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B1Span2p90_18_0_valid

theorem middlePrimal_replay_adv330B1Span2p90_18 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B1Span2p90_18.orders model_adv330B1Span2p90_18.signs := by
    simpa only [model_adv330B1Span2p90_18,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B1Span2p90_18.orders model_adv330B1Span2p90_18.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B1Span2p90_18.orders model_adv330B1Span2p90_18.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B1Span2p90_18.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B1Span2p90_18.extra.eval (chartPoint p X)≤model_adv330B1Span2p90_18.extra.bound := by
    simp only [model_adv330B1Span2p90_18,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B1Span2p90_18.signs i (model_adv330B1Span2p90_18.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B1Span2p90_18 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_adv330B1Span2p90_18,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B1Span2p90_18 valid_adv330B1Span2p90_18

private def model_adv330B1Span2p90_19 : ChartReplay 128 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 5321890350845293913131491565718735595913209423190118403085839942844673981366748807532681602271081358424 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B1Span2p90_19_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 3378590343064683187193430170089405307923934019073830708175190803516533054328245965210667267444750245687959685647103400457836756953007834720348313264833866959820086977400803341998596538999811243480892570969401411813458327239672626917345239654281251 (-2078847196270743006903/500000000000000000000:ℚ) true)

private def tree_adv330B1Span2p90_19 : ChartTree 4 0 :=
  .leaf leaf_adv330B1Span2p90_19_0

private theorem support_adv330B1Span2p90_19 : ∀ j, ((model_adv330B1Span2p90_19.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_adv330B1Span2p90_19_0_valid : leaf_adv330B1Span2p90_19_0.Valid model_adv330B1Span2p90_19 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p90_19) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B1Span2p90_19_0 (by decide +kernel)

private theorem valid_adv330B1Span2p90_19 : tree_adv330B1Span2p90_19.Valid model_adv330B1Span2p90_19 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B1Span2p90_19_0_valid

theorem middlePrimal_replay_adv330B1Span2p90_19 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B1Span2p90_19.orders model_adv330B1Span2p90_19.signs := by
    simpa only [model_adv330B1Span2p90_19,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B1Span2p90_19.orders model_adv330B1Span2p90_19.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B1Span2p90_19.orders model_adv330B1Span2p90_19.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B1Span2p90_19.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B1Span2p90_19.extra.eval (chartPoint p X)≤model_adv330B1Span2p90_19.extra.bound := by
    simp only [model_adv330B1Span2p90_19,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B1Span2p90_19.signs i (model_adv330B1Span2p90_19.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B1Span2p90_19 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_adv330B1Span2p90_19,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B1Span2p90_19 valid_adv330B1Span2p90_19

private def model_adv330B1Span2p90_20 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 2230708208832670093887333009291554636663357382186884 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B1Span2p90_20_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 3230800497221266767667426576640422545032262671535020343800010268411684156487557442488690486368926587106640250562249944246165154123598694892019057348463634100227573635117064616597915442136120712376308779599275711512423484167477620526738829999288363 (-2103870453035786059509/500000000000000000000:ℚ) true)

private def tree_adv330B1Span2p90_20 : ChartTree 2 0 :=
  .leaf leaf_adv330B1Span2p90_20_0

private theorem support_adv330B1Span2p90_20 : ∀ j, ((model_adv330B1Span2p90_20.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_adv330B1Span2p90_20_0_valid : leaf_adv330B1Span2p90_20_0.Valid model_adv330B1Span2p90_20 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p90_20) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B1Span2p90_20_0 (by decide +kernel)

private theorem valid_adv330B1Span2p90_20 : tree_adv330B1Span2p90_20.Valid model_adv330B1Span2p90_20 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B1Span2p90_20_0_valid

theorem middlePrimal_replay_adv330B1Span2p90_20 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B1Span2p90_20.orders model_adv330B1Span2p90_20.signs := by
    simpa only [model_adv330B1Span2p90_20,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B1Span2p90_20.orders model_adv330B1Span2p90_20.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B1Span2p90_20.orders model_adv330B1Span2p90_20.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B1Span2p90_20.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B1Span2p90_20.extra.eval (chartPoint p X)≤model_adv330B1Span2p90_20.extra.bound := by
    simp only [model_adv330B1Span2p90_20,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B1Span2p90_20.signs i (model_adv330B1Span2p90_20.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B1Span2p90_20 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_adv330B1Span2p90_20,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B1Span2p90_20 valid_adv330B1Span2p90_20

private def model_adv330B1Span2p90_21 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 172301113352711351373430077071067052845479313553584470003685283061733873976920 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B1Span2p90_21_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 2784000969532443691041174691822329170057053259494825187020061590597493908046124647164418298110225739903902799292447297733199867529000465211724230561685367372462385495603091004015231064696564071373308913654010730575751250579491337590252852178288674 (-520764591346432066137/125000000000000000000:ℚ) true)

private def tree_adv330B1Span2p90_21 : ChartTree 3 0 :=
  .leaf leaf_adv330B1Span2p90_21_0

private theorem support_adv330B1Span2p90_21 : ∀ j, ((model_adv330B1Span2p90_21.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_adv330B1Span2p90_21_0_valid : leaf_adv330B1Span2p90_21_0.Valid model_adv330B1Span2p90_21 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p90_21) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B1Span2p90_21_0 (by decide +kernel)

private theorem valid_adv330B1Span2p90_21 : tree_adv330B1Span2p90_21.Valid model_adv330B1Span2p90_21 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B1Span2p90_21_0_valid

theorem middlePrimal_replay_adv330B1Span2p90_21 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B1Span2p90_21.orders model_adv330B1Span2p90_21.signs := by
    simpa only [model_adv330B1Span2p90_21,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B1Span2p90_21.orders model_adv330B1Span2p90_21.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B1Span2p90_21.orders model_adv330B1Span2p90_21.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B1Span2p90_21.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B1Span2p90_21.extra.eval (chartPoint p X)≤model_adv330B1Span2p90_21.extra.bound := by
    simp only [model_adv330B1Span2p90_21,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B1Span2p90_21.signs i (model_adv330B1Span2p90_21.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B1Span2p90_21 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_adv330B1Span2p90_21,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B1Span2p90_21 valid_adv330B1Span2p90_21

private def model_adv330B1Span2p90_22 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 70064661289333648456094963536099570090662340164472929473808010362264123328116 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B1Span2p90_22_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3292612444028503135158959065925456394223872596126533292705181872401762784181312356623000742154065978390746860579145642500283582560566510870883509608211399122589576828399451995159075518868157165419995293347139866237470310995319718884382779789504546 (-1986902525063126019909/500000000000000000000:ℚ) true)

private def tree_adv330B1Span2p90_22 : ChartTree 3 0 :=
  .leaf leaf_adv330B1Span2p90_22_0

private theorem support_adv330B1Span2p90_22 : ∀ j, ((model_adv330B1Span2p90_22.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_adv330B1Span2p90_22_0_valid : leaf_adv330B1Span2p90_22_0.Valid model_adv330B1Span2p90_22 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p90_22) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B1Span2p90_22_0 (by decide +kernel)

private theorem valid_adv330B1Span2p90_22 : tree_adv330B1Span2p90_22.Valid model_adv330B1Span2p90_22 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B1Span2p90_22_0_valid

theorem middlePrimal_replay_adv330B1Span2p90_22 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B1Span2p90_22.orders model_adv330B1Span2p90_22.signs := by
    simpa only [model_adv330B1Span2p90_22,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B1Span2p90_22.orders model_adv330B1Span2p90_22.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B1Span2p90_22.orders model_adv330B1Span2p90_22.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B1Span2p90_22.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B1Span2p90_22.extra.eval (chartPoint p X)≤model_adv330B1Span2p90_22.extra.bound := by
    simp only [model_adv330B1Span2p90_22,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B1Span2p90_22.signs i (model_adv330B1Span2p90_22.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B1Span2p90_22 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_adv330B1Span2p90_22,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B1Span2p90_22 valid_adv330B1Span2p90_22

private def model_adv330B1Span2p90_23 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 71404254016087004447077136134833318714117608854156573879616657324038019968724 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B1Span2p90_23_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3233694207109684507968438807645172754883413732452317938850328025533995352611936695829764138704802226170133427858533646928878438289544405279475147932890220974086047761426833840836948112401374317425934000331802186411440623727494243643107284857389090 (-192841781622678939/50000000000000000:ℚ) true)

private def tree_adv330B1Span2p90_23 : ChartTree 3 0 :=
  .leaf leaf_adv330B1Span2p90_23_0

private theorem support_adv330B1Span2p90_23 : ∀ j, ((model_adv330B1Span2p90_23.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_adv330B1Span2p90_23_0_valid : leaf_adv330B1Span2p90_23_0.Valid model_adv330B1Span2p90_23 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p90_23) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B1Span2p90_23_0 (by decide +kernel)

private theorem valid_adv330B1Span2p90_23 : tree_adv330B1Span2p90_23.Valid model_adv330B1Span2p90_23 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B1Span2p90_23_0_valid

theorem middlePrimal_replay_adv330B1Span2p90_23 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B1Span2p90_23.orders model_adv330B1Span2p90_23.signs := by
    simpa only [model_adv330B1Span2p90_23,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B1Span2p90_23.orders model_adv330B1Span2p90_23.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B1Span2p90_23.orders model_adv330B1Span2p90_23.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B1Span2p90_23.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B1Span2p90_23.extra.eval (chartPoint p X)≤model_adv330B1Span2p90_23.extra.bound := by
    simp only [model_adv330B1Span2p90_23,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B1Span2p90_23.signs i (model_adv330B1Span2p90_23.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B1Span2p90_23 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_adv330B1Span2p90_23,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B1Span2p90_23 valid_adv330B1Span2p90_23

private def model_adv330B1Span2p90_24 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 2232333772055321222358108153646488818612070748551788 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B1Span2p90_24_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 811656734131311019945531136784489135439631932812613217800992126454373711771715226293919784619908025532105892174594450669788215275379390606593967701715683604721243134318942935850458166766340850821308006736206297510927414657085247522 (-263133950034781610703/62500000000000000000:ℚ) true)

private def tree_adv330B1Span2p90_24 : ChartTree 2 0 :=
  .leaf leaf_adv330B1Span2p90_24_0

private theorem support_adv330B1Span2p90_24 : ∀ j, ((model_adv330B1Span2p90_24.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_adv330B1Span2p90_24_0_valid : leaf_adv330B1Span2p90_24_0.Valid model_adv330B1Span2p90_24 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p90_24) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B1Span2p90_24_0 (by decide +kernel)

private theorem valid_adv330B1Span2p90_24 : tree_adv330B1Span2p90_24.Valid model_adv330B1Span2p90_24 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B1Span2p90_24_0_valid

theorem middlePrimal_replay_adv330B1Span2p90_24 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B1Span2p90_24.orders model_adv330B1Span2p90_24.signs := by
    simpa only [model_adv330B1Span2p90_24,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B1Span2p90_24.orders model_adv330B1Span2p90_24.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B1Span2p90_24.orders model_adv330B1Span2p90_24.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B1Span2p90_24.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B1Span2p90_24.extra.eval (chartPoint p X)≤model_adv330B1Span2p90_24.extra.bound := by
    simp only [model_adv330B1Span2p90_24,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B1Span2p90_24.signs i (model_adv330B1Span2p90_24.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B1Span2p90_24 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_adv330B1Span2p90_24,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B1Span2p90_24 valid_adv330B1Span2p90_24

private def model_adv330B1Span2p90_25 : ChartReplay 128 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 21492432438448671936960120 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B1Span2p90_25_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 15 667761619265100083343998870135316518636025067821489738189051229575331149185293524819290125467408945490179135686428004727032786464879673455272782018078517396298078785127436164656537557726454853104900480670162624309768290155456602112 (-2123552749274783662059/500000000000000000000:ℚ) true)

private def tree_adv330B1Span2p90_25 : ChartTree 1 0 :=
  .leaf leaf_adv330B1Span2p90_25_0

private theorem support_adv330B1Span2p90_25 : ∀ j, ((model_adv330B1Span2p90_25.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_adv330B1Span2p90_25_0_valid : leaf_adv330B1Span2p90_25_0.Valid model_adv330B1Span2p90_25 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p90_25) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B1Span2p90_25_0 (by decide +kernel)

private theorem valid_adv330B1Span2p90_25 : tree_adv330B1Span2p90_25.Valid model_adv330B1Span2p90_25 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B1Span2p90_25_0_valid

theorem middlePrimal_replay_adv330B1Span2p90_25 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B1Span2p90_25.orders model_adv330B1Span2p90_25.signs := by
    simpa only [model_adv330B1Span2p90_25,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B1Span2p90_25.orders model_adv330B1Span2p90_25.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B1Span2p90_25.orders model_adv330B1Span2p90_25.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B1Span2p90_25.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B1Span2p90_25.extra.eval (chartPoint p X)≤model_adv330B1Span2p90_25.extra.bound := by
    simp only [model_adv330B1Span2p90_25,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B1Span2p90_25.signs i (model_adv330B1Span2p90_25.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B1Span2p90_25 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_adv330B1Span2p90_25,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B1Span2p90_25 valid_adv330B1Span2p90_25
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (67/20 : ℝ)≤p) (hb : p≤(17/5 : ℝ))
    (i : Fin 26) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 26 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]]]
    let S : Fin 26 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,false],![false,true,false]],![![true,true,true],![false,true,false],![false,false,false]],![![true,true,true],![false,true,false],![true,true,true]],![![true,true,true],![false,true,false],![false,true,true]],![![true,true,true],![false,true,false],![true,false,true]],![![true,true,true],![false,true,false],![false,false,true]],![![true,true,true],![false,true,false],![true,true,false]],![![true,true,true],![false,true,false],![false,true,false]],![![true,true,true],![false,true,false],![true,false,false]],![![true,true,true],![false,true,false],![false,false,false]],![![true,true,true],![false,false,false],![true,true,true]],![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![false,false,false],![true,true,true]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,false,false]]]
    OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B1Span2p90_0 p ha hb X h
  · exact middlePrimal_replay_adv330B1Span2p90_1 p ha hb X h
  · exact middlePrimal_replay_adv330B1Span2p90_2 p ha hb X h
  · exact middlePrimal_replay_adv330B1Span2p90_3 p ha hb X h
  · exact middlePrimal_replay_adv330B1Span2p90_4 p ha hb X h
  · exact middlePrimal_replay_adv330B1Span2p90_5 p ha hb X h
  · exact middlePrimal_replay_adv330B1Span2p90_6 p ha hb X h
  · exact middlePrimal_replay_adv330B1Span2p90_7 p ha hb X h
  · exact middlePrimal_replay_adv330B1Span2p90_8 p ha hb X h
  · exact middlePrimal_replay_adv330B1Span2p90_9 p ha hb X h
  · exact middlePrimal_replay_adv330B1Span2p90_10 p ha hb X h
  · exact middlePrimal_replay_adv330B1Span2p90_11 p ha hb X h
  · exact middlePrimal_replay_adv330B1Span2p90_12 p ha hb X h
  · exact middlePrimal_replay_adv330B1Span2p90_13 p ha hb X h
  · exact middlePrimal_replay_adv330B1Span2p90_14 p ha hb X h
  · exact middlePrimal_replay_adv330B1Span2p90_15 p ha hb X h
  · exact middlePrimal_replay_adv330B1Span2p90_16 p ha hb X h
  · exact middlePrimal_replay_adv330B1Span2p90_17 p ha hb X h
  · exact middlePrimal_replay_adv330B1Span2p90_18 p ha hb X h
  · exact middlePrimal_replay_adv330B1Span2p90_19 p ha hb X h
  · exact middlePrimal_replay_adv330B1Span2p90_20 p ha hb X h
  · exact middlePrimal_replay_adv330B1Span2p90_21 p ha hb X h
  · exact middlePrimal_replay_adv330B1Span2p90_22 p ha hb X h
  · exact middlePrimal_replay_adv330B1Span2p90_23 p ha hb X h
  · exact middlePrimal_replay_adv330B1Span2p90_24 p ha hb X h
  · exact middlePrimal_replay_adv330B1Span2p90_25 p ha hb X h

#print axioms solution
