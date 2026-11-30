-- Prove2me | solution 1 for Hlawka350.advB0Span2p25
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:53:52.441857+00:00
-- url     : https://prove2.me/submissions/2804a1a8-ac3d-41f1-babc-77d529b48741

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerB0Span2N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10218188848498, 10218188848501), (10437698091100, 10437698091103), (10658515530170, 10658515530173),
  (10880629261682, 10880629261685), (11104027663924, 11104027663927), (11328699386796, 11328699386799), (11554633341661, 11554633341664),
  (11781818691713, 11781818691716), (12010244842831, 12010244842834), (12239901434882, 12239901434885), (12470778333457, 12470778333460),
  (12702865621994, 12702865621997), (12936153594288, 12936153594291), (13170632747346, 13170632747349), (13406293774572, 13406293774575),
  (13643127559271, 13643127559274), (13881125168442, 13881125168445), (14120277846845, 14120277846848), (14360577011341, 14360577011344),
  (14602014245461, 14602014245464), (14844581294229, 14844581294232), (15088270059188, 15088270059191), (15333072593648, 15333072593651),
  (15578981098122, 15578981098125), (15825987915954, 15825987915957), (16074085529126, 16074085529129), (16323266554233, 16323266554236),
  (16573523738611, 16573523738614), (16824849956627, 16824849956630), (17077238206111, 17077238206114), (17330681604917, 17330681604920),
  (17585173387627, 17585173387630), (17840706902370, 17840706902373), (18097275607764, 18097275607767), (18354873069972, 18354873069975),
  (18613492959856, 18613492959859), (18873129050251, 18873129050254), (19133775213319, 19133775213322), (19395425418007, 19395425418010),
  (19658073727593, 19658073727596), (19921714297314, 19921714297317), (20186341372078, 20186341372081), (20451949284254, 20451949284257),
  (20718532451538, 20718532451541), (20986085374885, 20986085374888), (21254602636517, 21254602636520), (21524078897990, 21524078897993),
  (21794508898328, 21794508898331), (22065887452216, 22065887452219), (22338209448252, 22338209448255), (22611469847250, 22611469847253),
  (22885663680601, 22885663680604), (23160786048686, 23160786048689), (23436832119331, 23436832119334), (23713797126317, 23713797126320),
  (23991676367932, 23991676367935), (24270465205566, 24270465205569), (24550159062348, 24550159062351), (24830753421827, 24830753421830),
  (25112243826685, 25112243826688), (25394625877494, 25394625877497), (25677895231506, 25677895231509), (25962047601475, 25962047601478),
  (26247078754522, 26247078754525)
]

def supportGridAdverse375BLowerB0Span2N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerB0Span2N64[i.val]!⟩

theorem supportGridValidAdverse375BLowerB0Span2N64 : supportGridAdverse375BLowerB0Span2N64.Valid (71/51:ℚ) (71/51:ℚ) := by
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
private def cap_adv350B0Span2_71_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_71_0_valid : cap_adv350B0Span2_71_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_71_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_71_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_71_1_valid : cap_adv350B0Span2_71_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_71_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_71_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_71_2_valid : cap_adv350B0Span2_71_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_71_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_71_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(10483721/50000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_71_3_valid : cap_adv350B0Span2_71_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_71_3) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_71_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_71_4_valid : cap_adv350B0Span2_71_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_71_4) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_71_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_71_5_valid : cap_adv350B0Span2_71_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_71_5) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B0Span2_71 : ChartReplay 64 53 6 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 6782022516714538285864419830759876732861495028457072487869612538330694124649727177190549945602518551043063075621973083470945521926205108931697244820585786381658402930231727690087525647180149639407765170308605670605830633542129387041437897100826353301347672886281775968361270112357300786105711192760418596134144717923348944739747399138909078462095746762011706226518689226604588068722097598269467453080675467344329444327448573027581774702104202217458311624126086490213582603896551123165666183119596085630719497258484704093354448045825458867018741967122303780420623368613741105624632764771292166137809540774647184479014626012302939804956933001920389160414666214342199377102282226951942328870234641590630502685859463723282572583443300126401006906641663525690058841319000744754267655927265950048665379463211974538726595300418648284919595945070512156024069919165592554724663949751482880266240001858306857847604033748799690831812231646424850670074890172227776197784694559098184807310754243937202356444545028887534853438173136698487049180910199805471293279710129745104616956665647306655541823955358925116394370372645503442671579244398740074476141837966846944005673160718065769003467142351510133022136511490549418873479421662993762968315872099583505997527433428428537302425054076311829118399353194390312032823613872145588415365547082772014144674118640506191338554389854860186616637 j.val
  caps := ![cap_adv350B0Span2_71_0,cap_adv350B0Span2_71_1,cap_adv350B0Span2_71_2,cap_adv350B0Span2_71_3,cap_adv350B0Span2_71_4,cap_adv350B0Span2_71_5]
  extra := asRow 0 0

private def leaf_adv350B0Span2_71_0 : ReplayLeaf 53 6 := (decodeReplayLeaf 16 4027581024910750316087544876541859377685840528016956609213237683433799453755205106647800145927163203024708843455764005002294803212569896071183743105416686575190348981551138239151099947063017812353064526958765668937421857547914585746167907409297920 (-2319417812051861253/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_71_1 : ReplayLeaf 53 6 := (decodeReplayLeaf 16 3794539103820943718154765790652528678574748696365922566698647098813101379551070502400415114543808456447912355439178390298748683471908139334350274975147055470631556664297339618916312231691989657335378233160928157825051953180303594987949146898124934 (-273151603097788637709/62500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_71_2 : ReplayLeaf 53 6 := (decodeReplayLeaf 16 3911446431522449266830382920326760642126694605564872903420009910918278261540183936658254630502759195243637125351215649222873853763115352919829818969451396002460997925775770018788247673419906610706056348709026570767971136678961998752239159786701314 (-2252537819135215887/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_71_3 : ReplayLeaf 53 6 := (decodeReplayLeaf 16 4024318516520944750525614791294913346348712260405770952728430081964051049350163674844999944597032426577479027598486056729422475859621110591403116929093536612293692173857410732113720866082339706329537536018906671195787340874637356612138754418188420 (-2317539003701541087/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_71_4 : ReplayLeaf 53 6 := (decodeReplayLeaf 16 3983596170971405590340255745716508068918851639375662242576703648277807206167718701422145065565654846740096937720400005925298756696197283976767559062434212736214375052487957960131701023238508916077097103810999104415809399102438977455853357799407874 (-2294087668870776087/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_71_5 : ReplayLeaf 53 6 := (decodeReplayLeaf 16 3990876809230306888408219440628147812047427229542225324162042011972465241687160534217987779380410595071427783427655780968954484677109020983187553007048075704066772110703226745570997226714136674820133942009111101639299542576906993269255395599286528 (-2298280491061821178173/500000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_71_6 : ReplayLeaf 53 6 := (decodeReplayLeaf 16 2472557446383434403079426243800476732085049609171808346932496423024508962113355141917791976918489972259594406050942804435525113776237858384733945699139552665990393702322969078224044632576807881566385957049186306086068034386242447822517602053300354 (-44758177357687062177/10000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_71_7 : ReplayLeaf 53 6 := (decodeReplayLeaf 16 3756757274495511606494492826062502909205547099989390298480658475263213380140766367896926360221127414074985166722927381146200876495382785710399114024463948224355724710453033974201388467563915377998221448477090504558415322529506021946393584422977795 (-2255572086305887413/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_71_8 : ReplayLeaf 53 6 := (decodeReplayLeaf 16 3106470575484847220673476708337373309562232111012976190685800294255346610075419740318220414403363226683492174181183405158038423018381795858574915849456363269406636823844748733074540329336520933442792606882163570980222261504764909841926002566152320 (-140318103123108700371/31250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_71_9 : ReplayLeaf 53 6 := (decodeReplayLeaf 16 2472557446383434403079426243800476732051660074640495431157991503547968553544182945273020681111003194226470610242077241292407604582722080605307725395400877150097951894500996763044965298554467372727731490708053686541022060571175118657542128113336448 (-2237908836852803650881/500000000000000000000:ℚ) true)

private def tree_adv350B0Span2_71 : ChartTree 53 6 :=
  .split 2 false
    (.split 1 false
      (.split 2 true
        (.split 1 true
          (.leaf leaf_adv350B0Span2_71_0)
          (.leaf leaf_adv350B0Span2_71_1))
        (.leaf leaf_adv350B0Span2_71_2))
      (.leaf leaf_adv350B0Span2_71_3))
    (.split 0 false
      (.split 2 true
        (.leaf leaf_adv350B0Span2_71_4)
        (.split 0 true
          (.leaf leaf_adv350B0Span2_71_5)
          (.leaf leaf_adv350B0Span2_71_6)))
      (.split 2 true
        (.leaf leaf_adv350B0Span2_71_7)
        (.split 0 true
          (.leaf leaf_adv350B0Span2_71_8)
          (.leaf leaf_adv350B0Span2_71_9))))

private theorem support_adv350B0Span2_71 : ∀ j, ((model_adv350B0Span2_71.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_71_0_valid : leaf_adv350B0Span2_71_0.Valid model_adv350B0Span2_71 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_71) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false) leaf_adv350B0Span2_71_0 (by decide +kernel)
private theorem leaf_adv350B0Span2_71_1_valid : leaf_adv350B0Span2_71_1.Valid model_adv350B0Span2_71 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_71) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_adv350B0Span2_71_1 (by decide +kernel)
private theorem leaf_adv350B0Span2_71_2_valid : leaf_adv350B0Span2_71_2.Valid model_adv350B0Span2_71 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_71) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_adv350B0Span2_71_2 (by decide +kernel)
private theorem leaf_adv350B0Span2_71_3_valid : leaf_adv350B0Span2_71_3.Valid model_adv350B0Span2_71 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_71) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true) leaf_adv350B0Span2_71_3 (by decide +kernel)
private theorem leaf_adv350B0Span2_71_4_valid : leaf_adv350B0Span2_71_4.Valid model_adv350B0Span2_71 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_71) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false) leaf_adv350B0Span2_71_4 (by decide +kernel)
private theorem leaf_adv350B0Span2_71_5_valid : leaf_adv350B0Span2_71_5.Valid model_adv350B0Span2_71 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_71) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false) leaf_adv350B0Span2_71_5 (by decide +kernel)
private theorem leaf_adv350B0Span2_71_6_valid : leaf_adv350B0Span2_71_6.Valid model_adv350B0Span2_71 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_71) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true true) leaf_adv350B0Span2_71_6 (by decide +kernel)
private theorem leaf_adv350B0Span2_71_7_valid : leaf_adv350B0Span2_71_7.Valid model_adv350B0Span2_71 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_71) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false) leaf_adv350B0Span2_71_7 (by decide +kernel)
private theorem leaf_adv350B0Span2_71_8_valid : leaf_adv350B0Span2_71_8.Valid model_adv350B0Span2_71 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_71) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true false) leaf_adv350B0Span2_71_8 (by decide +kernel)
private theorem leaf_adv350B0Span2_71_9_valid : leaf_adv350B0Span2_71_9.Valid model_adv350B0Span2_71 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_71) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true) leaf_adv350B0Span2_71_9 (by decide +kernel)

private theorem valid_adv350B0Span2_71 : tree_adv350B0Span2_71.Valid model_adv350B0Span2_71 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B0Span2_71_0_valid,leaf_adv350B0Span2_71_1_valid⟩,leaf_adv350B0Span2_71_2_valid⟩,leaf_adv350B0Span2_71_3_valid⟩,⟨⟨leaf_adv350B0Span2_71_4_valid,⟨leaf_adv350B0Span2_71_5_valid,leaf_adv350B0Span2_71_6_valid⟩⟩,⟨leaf_adv350B0Span2_71_7_valid,⟨leaf_adv350B0Span2_71_8_valid,leaf_adv350B0Span2_71_9_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B0Span2_71 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_71.orders model_adv350B0Span2_71.signs := by
    simpa only [model_adv350B0Span2_71,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_71.orders model_adv350B0Span2_71.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_71.orders model_adv350B0Span2_71.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_71.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B0Span2_71_0_valid
    · exact cap_adv350B0Span2_71_1_valid
    · exact cap_adv350B0Span2_71_2_valid
    · exact cap_adv350B0Span2_71_3_valid
    · exact cap_adv350B0Span2_71_4_valid
    · exact cap_adv350B0Span2_71_5_valid
  have hExtra : model_adv350B0Span2_71.extra.eval (chartPoint p X)≤model_adv350B0Span2_71.extra.bound := by
    simp only [model_adv350B0Span2_71,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_71.signs i (model_adv350B0Span2_71.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_71 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_71,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_71 valid_adv350B0Span2_71
private def cap_adv350B0Span2_72_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_72_4_valid : cap_adv350B0Span2_72_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_72_4) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_72_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_72_6_valid : cap_adv350B0Span2_72_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_72_6) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B0Span2_72 : ChartReplay 64 29 7 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 2945830606119092948688804201486787686694582296357130326805626838436344052339570268840676678478562353598969548238928810815665143130997428223300887964762395121538374345262023746814619165954296431626445849224719778940243417134030379195681794336845632264060094143438866290440462669546940617471678176928001028149825161445073716868454686816132350636407039537990453074155115223714816027104236854471140764934774948301174624725384366546395130032110520362359545299110181276454841702880051892671793571027273029308956553783449908205100152528903648207268871690139433191148054797008878142569577697787496382321605620631948957548600044477327684504014348148940864077331170027084743133998624197548969539862234814028553281535160843800946145323880043511478257706804703147 j.val
  caps := ![cap_adv350B0Span2_71_0,cap_adv350B0Span2_71_1,cap_adv350B0Span2_71_2,cap_adv350B0Span2_71_3,cap_adv350B0Span2_72_4,cap_adv350B0Span2_71_4,cap_adv350B0Span2_72_6]
  extra := asRow 0 0

private def leaf_adv350B0Span2_72_0 : ReplayLeaf 29 7 := (decodeReplayLeaf 16 4027316544369534409036488205918677891903369086865716330848001246442526072214366387351985856677822952792715000669544860410725704007939108470534454391953186631067592047446647492546422622654896405826374056735346088582682596576039761690398224737730816 (-231926549171222874747/50000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_72_1 : ReplayLeaf 29 7 := (decodeReplayLeaf 16 3698517143388199413539591956037306782789239702659638526223483712746767642752107957268313990215196836012061270220325815428971566831306934953927703283322567096858050866030748525983060478293888681759779410159412607383771068045501569476197602241089664 (-332799270475413/78125000000000:ℚ) true)
private def leaf_adv350B0Span2_72_2 : ReplayLeaf 29 7 := (decodeReplayLeaf 16 3652738801941860336309661299800678107269533197193193455437123548825360056951518110651648616894780223374602442208912119496893507423379624727423455714201396793611430349780668236269245172460659966241601032158165703718965939137613231977157175174418562 (-525888079308522531/125000000000000000:ℚ) true)
private def leaf_adv350B0Span2_72_3 : ReplayLeaf 29 7 := (decodeReplayLeaf 16 3830055683618257328404589915621745557901959979552943010045860074468765500042312532947427202246569149374212374169789349487747589240927579404394186742425357833419122503692194369498617231242171839791860417923120746175896888727186988554552604762525954 (-17645329791767538843/4000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_72_4 : ReplayLeaf 29 7 := (decodeReplayLeaf 16 3770092313577879105707848342525926053145740457578406177103165649447955977565367499463934429065404229366254966217489429560968916702647550026379346846005554255066964215445876052543490850144056549088903995123268542295524779666988913220329335212712064 (-542783564693259921/125000000000000000:ℚ) true)
private def leaf_adv350B0Span2_72_5 : ReplayLeaf 29 7 := (decodeReplayLeaf 16 4006074256000094978047055191679961135958094629704875813759637174064328345662729430070552409741035029353710419693449655625190183814863563930746662705496934100592693234599218556254485741041484197347115790065388572070098989592445312710677221050691722 (-1153516232009193699/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_72_6 : ReplayLeaf 29 7 := (decodeReplayLeaf 16 3990605816956245740545188746124182693824944700478708993296493730319765428393140717938286461986338222160380233164127773700004197344859666325541076342289631103639248470772107725706195891188217071335503751250910489617059280160876521563683940152492166 (-2298124403434963263/500000000000000000:ℚ) true)

private def tree_adv350B0Span2_72 : ChartTree 29 7 :=
  .split 2 true
    (.split 2 false
      (.split 0 false
        (.split 1 false
          (.split 0 true
            (.split 1 true
              (.leaf leaf_adv350B0Span2_72_0)
              (.leaf leaf_adv350B0Span2_72_1))
            (.leaf leaf_adv350B0Span2_72_2))
          (.leaf leaf_adv350B0Span2_72_3))
        (.leaf leaf_adv350B0Span2_72_4))
      (.leaf leaf_adv350B0Span2_72_5))
    (.leaf leaf_adv350B0Span2_72_6)

private theorem support_adv350B0Span2_72 : ∀ j, ((model_adv350B0Span2_72.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_72_0_valid : leaf_adv350B0Span2_72_0.Valid model_adv350B0Span2_72 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_72) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false) leaf_adv350B0Span2_72_0 (by decide +kernel)
private theorem leaf_adv350B0Span2_72_1_valid : leaf_adv350B0Span2_72_1.Valid model_adv350B0Span2_72 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_72) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_adv350B0Span2_72_1 (by decide +kernel)
private theorem leaf_adv350B0Span2_72_2_valid : leaf_adv350B0Span2_72_2.Valid model_adv350B0Span2_72 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_72) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_adv350B0Span2_72_2 (by decide +kernel)
private theorem leaf_adv350B0Span2_72_3_valid : leaf_adv350B0Span2_72_3.Valid model_adv350B0Span2_72 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_72) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) leaf_adv350B0Span2_72_3 (by decide +kernel)
private theorem leaf_adv350B0Span2_72_4_valid : leaf_adv350B0Span2_72_4.Valid model_adv350B0Span2_72 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_72) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_adv350B0Span2_72_4 (by decide +kernel)
private theorem leaf_adv350B0Span2_72_5_valid : leaf_adv350B0Span2_72_5.Valid model_adv350B0Span2_72 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_72) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_adv350B0Span2_72_5 (by decide +kernel)
private theorem leaf_adv350B0Span2_72_6_valid : leaf_adv350B0Span2_72_6.Valid model_adv350B0Span2_72 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_72) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B0Span2_72_6 (by decide +kernel)

private theorem valid_adv350B0Span2_72 : tree_adv350B0Span2_72.Valid model_adv350B0Span2_72 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv350B0Span2_72_0_valid,leaf_adv350B0Span2_72_1_valid⟩,leaf_adv350B0Span2_72_2_valid⟩,leaf_adv350B0Span2_72_3_valid⟩,leaf_adv350B0Span2_72_4_valid⟩,leaf_adv350B0Span2_72_5_valid⟩,leaf_adv350B0Span2_72_6_valid⟩

theorem middlePrimal_replay_adv350B0Span2_72 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_72.orders model_adv350B0Span2_72.signs := by
    simpa only [model_adv350B0Span2_72,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_72.orders model_adv350B0Span2_72.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_72.orders model_adv350B0Span2_72.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_72.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B0Span2_71_0_valid
    · exact cap_adv350B0Span2_71_1_valid
    · exact cap_adv350B0Span2_71_2_valid
    · exact cap_adv350B0Span2_71_3_valid
    · exact cap_adv350B0Span2_72_4_valid
    · exact cap_adv350B0Span2_71_4_valid
    · exact cap_adv350B0Span2_72_6_valid
  have hExtra : model_adv350B0Span2_72.extra.eval (chartPoint p X)≤model_adv350B0Span2_72.extra.bound := by
    simp only [model_adv350B0Span2_72,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_72.signs i (model_adv350B0Span2_72.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_72 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_72,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_72 valid_adv350B0Span2_72
private def model_adv350B0Span2_73 : ChartReplay 64 16 3 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 341024801965193822146298168828017068628704805798527345535456816994924179177149793746970560619655555061804039874773330750616899197843918435595494346104415254449941916118036275914958009054790014596982139360561112772964474068539391093504909235004115279738221195775159140271464981932342591318144870964795509074199268512575760642722387388246679295002341979201347825184202662236153450351731434370649061814055425840475832 j.val
  caps := ![cap_adv350B0Span2_71_2,cap_adv350B0Span2_71_3,cap_adv350B0Span2_72_4]
  extra := asRow 0 0

private def leaf_adv350B0Span2_73_0 : ReplayLeaf 16 3 := (decodeReplayLeaf 16 4892627902956118005166956923620864641209497047331269010365046052322233827320930911424401160980055073892947072079069566086620887536914500060530768290855586743886051045138388071244173626802233405664937124079483448013256198708139754882322174630265088 (-579488603717014819/125000000000000000:ℚ) true)
private def leaf_adv350B0Span2_73_1 : ReplayLeaf 16 3 := (decodeReplayLeaf 16 3723761959514837151893382277798875022266031389502205898936552172408976583883838468031700571181243663820298774243806609464342980391361178296556787499594557999003236385780118855883637697803622276477541275797872994443164748249098683029022159818731648 (-1072226707973853213/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_73_2 : ReplayLeaf 16 3 := (decodeReplayLeaf 16 3724289409875250657970167067000587897687165093711317857938815949232685298119622117375278066671801796165245338621763555946590707137850535497727050255203203589027235817194905023852074908748965981951041083226427760035807185712896876788382222301364480 (-1072378576080209949/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_73_3 : ReplayLeaf 16 3 := (decodeReplayLeaf 16 3734918250928191838360709422766912198479446977100174703627507071671038216697223173034657166934765553688845317155161939313563620018505629600274982494794052567072891087622607765851639608092213627469366212026640878443970318305640736040925339431379072 (-2150878184004926913/500000000000000000:ℚ) true)

private def tree_adv350B0Span2_73 : ChartTree 16 3 :=
  .split 0 false
    (.split 1 false
      (.split 2 false
        (.leaf leaf_adv350B0Span2_73_0)
        (.leaf leaf_adv350B0Span2_73_1))
      (.leaf leaf_adv350B0Span2_73_2))
    (.leaf leaf_adv350B0Span2_73_3)

private theorem support_adv350B0Span2_73 : ∀ j, ((model_adv350B0Span2_73.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_73_0_valid : leaf_adv350B0Span2_73_0.Valid model_adv350B0Span2_73 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_73) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false) leaf_adv350B0Span2_73_0 (by decide +kernel)
private theorem leaf_adv350B0Span2_73_1_valid : leaf_adv350B0Span2_73_1.Valid model_adv350B0Span2_73 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_73) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_adv350B0Span2_73_1 (by decide +kernel)
private theorem leaf_adv350B0Span2_73_2_valid : leaf_adv350B0Span2_73_2.Valid model_adv350B0Span2_73 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_73) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true) leaf_adv350B0Span2_73_2 (by decide +kernel)
private theorem leaf_adv350B0Span2_73_3_valid : leaf_adv350B0Span2_73_3.Valid model_adv350B0Span2_73 ((tailRatioRanges (1:ℚ)).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_73) (R:=(tailRatioRanges (1:ℚ)).bisect 0 false true) leaf_adv350B0Span2_73_3 (by decide +kernel)

private theorem valid_adv350B0Span2_73 : tree_adv350B0Span2_73.Valid model_adv350B0Span2_73 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350B0Span2_73_0_valid,leaf_adv350B0Span2_73_1_valid⟩,leaf_adv350B0Span2_73_2_valid⟩,leaf_adv350B0Span2_73_3_valid⟩

theorem middlePrimal_replay_adv350B0Span2_73 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_73.orders model_adv350B0Span2_73.signs := by
    simpa only [model_adv350B0Span2_73,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_73.orders model_adv350B0Span2_73.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_73.orders model_adv350B0Span2_73.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_73.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B0Span2_71_2_valid
    · exact cap_adv350B0Span2_71_3_valid
    · exact cap_adv350B0Span2_72_4_valid
  have hExtra : model_adv350B0Span2_73.extra.eval (chartPoint p X)≤model_adv350B0Span2_73.extra.bound := by
    simp only [model_adv350B0Span2_73,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_73.signs i (model_adv350B0Span2_73.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_73 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_73,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_73 valid_adv350B0Span2_73
private def cap_adv350B0Span2_74_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(890377/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_74_1_valid : cap_adv350B0Span2_74_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_74_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_74_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1224946585231/1250000000000:ℚ),(890747/10000000:ℚ),(4872883/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_74_2_valid : cap_adv350B0Span2_74_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_74_2) (p:=(7/2:ℚ)) (caps:=![⟨(78125000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_74_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_74_6_valid : cap_adv350B0Span2_74_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_74_6) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B0Span2_74 : ChartReplay 64 33 7 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 108967856515777511187547455855360808155908670314624252906798613692148865777211219884480282025672556456866697427580901427117237066445014386073833040112648387453269663471252636799329477444631962471131555082980314246373649479393917985689995990368470827489652785863477918664458450939162643992578595210333027641047177409594161499673711215610111370278542612436808317854689992868952436150662252647715935635558344204677407095905316301053103347621275112221969591656619531796733692769276475367270735198502896157258925782203212316441371935753202928880403042401056937603137858609538851103341955836861918157796053928750032239526752761013670528269056312415248181894739738568318143185532057542605228956152599385525398482962028622480926630369018863628457854117810348558578538094590582455280810710240908431052495149870192793899081788988215869921273145675859642874712518802 j.val
  caps := ![cap_adv350B0Span2_71_0,cap_adv350B0Span2_74_1,cap_adv350B0Span2_74_2,cap_adv350B0Span2_71_4,cap_adv350B0Span2_72_6,cap_adv350B0Span2_72_4,cap_adv350B0Span2_74_6]
  extra := asRow 0 0

private def leaf_adv350B0Span2_74_0 : ReplayLeaf 33 7 := (decodeReplayLeaf 16 4025666835923749484466424183475752940888487666956336588319243277521976528528285040625961600478760647598584361413185938651958033030917194647590050897326982129019648800866077767465109428077134089560003613210539683309848571869624389641906009116799106 (-46366309207607379/10000000000000000:ℚ) true)
private def leaf_adv350B0Span2_74_1 : ReplayLeaf 33 7 := (decodeReplayLeaf 16 3983745107325027485913489907945532822682416218951974032894086502413687865301337511374655480530412137296028723684821132363348343938886804929587843122885816050276646707367295695161545188098784075841390969688343764730872313744094543049068549225914498 (-1147086700730646948231/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_74_2 : ReplayLeaf 33 7 := (decodeReplayLeaf 16 3742632466406818150474055210473789676623206195513002679832785297016722524034979173971704955603768180108312388751537996846745482945866439277280859122261815000389796226739923071778092912087112985092335828952993172984086175481455412331515755364933760 (-134707541217857073/31250000000000000:ℚ) true)
private def leaf_adv350B0Span2_74_3 : ReplayLeaf 33 7 := (decodeReplayLeaf 16 3336682080729484585737328007941497258946752587253743621858523213322569866785073707643127674797916156789700335642883749173013961707453589511788238333737705367609357379414472841272909875033396426332286302860296773737352000962051522791940452645683330 (-38430809051780973/10000000000000000:ℚ) true)
private def leaf_adv350B0Span2_74_4 : ReplayLeaf 33 7 := (decodeReplayLeaf 16 3919292210051467820484828837070804283177088689236072230829870910565058175152885586588817742124464575108687524424329121575120941930944773069955364443037303359207219163485720613233120783492267603211248417776933127484258189300194918577171077070516354 (-451411209197625879/100000000000000000:ℚ) true)
private def leaf_adv350B0Span2_74_5 : ReplayLeaf 33 7 := (decodeReplayLeaf 16 3978832004893770499222413750968740575053233122801146527798253034864847556464988664969097491312175545741268059767826513516918395216451867264482888063597812971041328954558046873196747946658964990566621602918341412103590759558520964841933388319731842 (-572836017631256787/125000000000000000:ℚ) true)
private def leaf_adv350B0Span2_74_6 : ReplayLeaf 33 7 := (decodeReplayLeaf 16 3836236932997536245567881395487268454461959182829980966381313792187972223776879162560024728077527365493620798008480016111466038830630783148975782531532785528327996073507875813485734876241586196720651047124555000538163305767722970553582178654933120 (-1104612952054015587/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_74_7 : ReplayLeaf 33 7 := (decodeReplayLeaf 16 4010476552060089709197514316299504791451687029473203824707824796779904394921638512107750380983176677121035933871054496207628772724777438081467965920057929485050305645019855934573380665783136323553912590158705379529825097896391697468741762985304194 (-2309567626280364111/500000000000000000:ℚ) true)

private def tree_adv350B0Span2_74 : ChartTree 33 7 :=
  .split 1 true
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.split 0 true
            (.split 0 false
              (.split 1 false
                (.leaf leaf_adv350B0Span2_74_0)
                (.leaf leaf_adv350B0Span2_74_1))
              (.leaf leaf_adv350B0Span2_74_2))
            (.leaf leaf_adv350B0Span2_74_3))
          (.leaf leaf_adv350B0Span2_74_4))
        (.leaf leaf_adv350B0Span2_74_5))
      (.leaf leaf_adv350B0Span2_74_6))
    (.leaf leaf_adv350B0Span2_74_7)

private theorem support_adv350B0Span2_74 : ∀ j, ((model_adv350B0Span2_74.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_74_0_valid : leaf_adv350B0Span2_74_0.Valid model_adv350B0Span2_74 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_74) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false) leaf_adv350B0Span2_74_0 (by decide +kernel)
private theorem leaf_adv350B0Span2_74_1_valid : leaf_adv350B0Span2_74_1.Valid model_adv350B0Span2_74 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_74) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_adv350B0Span2_74_1 (by decide +kernel)
private theorem leaf_adv350B0Span2_74_2_valid : leaf_adv350B0Span2_74_2.Valid model_adv350B0Span2_74 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_74) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true) leaf_adv350B0Span2_74_2 (by decide +kernel)
private theorem leaf_adv350B0Span2_74_3_valid : leaf_adv350B0Span2_74_3.Valid model_adv350B0Span2_74 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_74) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_adv350B0Span2_74_3 (by decide +kernel)
private theorem leaf_adv350B0Span2_74_4_valid : leaf_adv350B0Span2_74_4.Valid model_adv350B0Span2_74 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_74) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv350B0Span2_74_4 (by decide +kernel)
private theorem leaf_adv350B0Span2_74_5_valid : leaf_adv350B0Span2_74_5.Valid model_adv350B0Span2_74 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_74) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv350B0Span2_74_5 (by decide +kernel)
private theorem leaf_adv350B0Span2_74_6_valid : leaf_adv350B0Span2_74_6.Valid model_adv350B0Span2_74 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_74) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) leaf_adv350B0Span2_74_6 (by decide +kernel)
private theorem leaf_adv350B0Span2_74_7_valid : leaf_adv350B0Span2_74_7.Valid model_adv350B0Span2_74 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_74) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B0Span2_74_7 (by decide +kernel)

private theorem valid_adv350B0Span2_74 : tree_adv350B0Span2_74.Valid model_adv350B0Span2_74 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_adv350B0Span2_74_0_valid,leaf_adv350B0Span2_74_1_valid⟩,leaf_adv350B0Span2_74_2_valid⟩,leaf_adv350B0Span2_74_3_valid⟩,leaf_adv350B0Span2_74_4_valid⟩,leaf_adv350B0Span2_74_5_valid⟩,leaf_adv350B0Span2_74_6_valid⟩,leaf_adv350B0Span2_74_7_valid⟩

theorem middlePrimal_replay_adv350B0Span2_74 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_74.orders model_adv350B0Span2_74.signs := by
    simpa only [model_adv350B0Span2_74,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_74.orders model_adv350B0Span2_74.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_74.orders model_adv350B0Span2_74.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_74.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B0Span2_71_0_valid
    · exact cap_adv350B0Span2_74_1_valid
    · exact cap_adv350B0Span2_74_2_valid
    · exact cap_adv350B0Span2_71_4_valid
    · exact cap_adv350B0Span2_72_6_valid
    · exact cap_adv350B0Span2_72_4_valid
    · exact cap_adv350B0Span2_74_6_valid
  have hExtra : model_adv350B0Span2_74.extra.eval (chartPoint p X)≤model_adv350B0Span2_74.extra.bound := by
    simp only [model_adv350B0Span2_74,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_74.signs i (model_adv350B0Span2_74.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_74 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_74,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_74 valid_adv350B0Span2_74
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (7/2 : ℝ)≤p) (hb : p≤(71/20 : ℝ))
    (i : Fin 4) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 4 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 4 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,true,true]],![![true,true,true],![true,false,false],![true,false,true]],![![true,true,true],![true,false,false],![false,false,true]],![![true,true,true],![true,false,false],![true,true,false]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B0Span2_71 p ha hb X h
  · exact middlePrimal_replay_adv350B0Span2_72 p ha hb X h
  · exact middlePrimal_replay_adv350B0Span2_73 p ha hb X h
  · exact middlePrimal_replay_adv350B0Span2_74 p ha hb X h

#print axioms solution
