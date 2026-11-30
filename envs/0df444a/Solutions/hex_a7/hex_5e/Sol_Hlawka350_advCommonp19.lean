-- Prove2me | solution 1 for Hlawka350.advCommonp19
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:32:33.361513+00:00
-- url     : https://prove2.me/submissions/383c8217-b992-4089-8412-722547d6ff51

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
private def cap_adv350Common_50_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_50_0_valid : cap_adv350Common_50_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_50_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_50_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_50_1_valid : cap_adv350Common_50_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_50_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_50_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_50_2_valid : cap_adv350Common_50_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_50_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_50_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_50_3_valid : cap_adv350Common_50_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_50_3) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_50_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_50_4_valid : cap_adv350Common_50_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_50_4) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_50_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_50_5_valid : cap_adv350Common_50_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_50_5) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_50_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_50_6_valid : cap_adv350Common_50_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_50_6) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_50 : ChartReplay 64 59 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 768475444604479594252812499192532091775233366959189940567308082096019902062990006923715866102897394195332355054491583174672613590873364547262606666798329381398788540437265864926911665528181312311486338848158523600528565866443534761203550495844464768546463536433561840771559060896148700131386489433094640988460866178514033737034711209960089929262782795420510316194190857366034126197325414968153408035875356933989677815250298785049518202519969415670083314498942990194816584784125972972762535251111646781410847845849884665890132896747582173946988312053625775330626557268357304200722912107323980955180944502019788456617149212187288748321136033277468381244347798333571534201326412822718158493071443487479073309113417962472413832691606774153009478779145179619769729197001068256781312618969380106678281689538913402031201009331967580439690548965194017160567534766920425998514053202066663693997827356169256621567050876233943237437182120388095727202431912917207131003595688149390455945860565394611289576398903551965279233357689156768897570272386705848525510910364150925035180487455174804767444533762946726425003575189491032498117532474910604420268365144570838448358971773505432414902967669718148499222962936535633728609517502033072140216374484359151488545770948424069340633365235584525247027507224716848072812375827190776695842441914701343535428055109906495039724564554141837641325462844847969490316486878041094937006606585468761107833021073768173725946503184382910106745744151368247188958412227514187296474493561009561343674933032329088 j.val
  caps := ![cap_adv350Common_50_0,cap_adv350Common_50_1,cap_adv350Common_50_2,cap_adv350Common_50_3,cap_adv350Common_50_4,cap_adv350Common_50_5,cap_adv350Common_50_6]
  extra := asRow 0 0

private def leaf_adv350Common_50_0 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 753792777048818122619342253285835171077935875000229439092168308483560401304784187400646874506274064981535961294063258987586922558830195777314374781817314789008396537280038069364575678899850426227482945239399535093381473741909203947756791728165120 (-1159371760917960910809/250000000000000000000:ℚ) true)
private def leaf_adv350Common_50_1 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 312367668992896845640776176083974769987494467510759259119094162454410647863223183796491525010707096430776203739551178514946533630835547674991237304400380825527568987662208021454922744376895170807519417106162416509010345337723932649627294481191169 (-2304322901389801047627/500000000000000000000:ℚ) true)
private def leaf_adv350Common_50_2 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 454969513091288638766250810536258639900849460669298898784926734706732463304830768458608432808984916644355623348066590434631709899115363685467861294821289851423482865543482483309543168944616393711176699478141583555113970261176625904600449194201216 (-557478260643527538603/125000000000000000000:ℚ) true)
private def leaf_adv350Common_50_3 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 2809568663420448036800660404922797304527292110611965451606838926524745696825348125703200774116841647595362884223300313218096889728854204236559149641130920767502114697031702381691886537959414255658464054022152900939432148573880392585398554979303684 (-1123130730256742991/250000000000000000:ℚ) true)
private def leaf_adv350Common_50_4 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 1050407938445672195141374383194264769035657599973194817125834449639363545683623491149791926634356960050384332143883292439069950143430251403880396466398214082597733747001152934345980180901605658186065748967915383263773008433613501534217264675291266 (-2307292303876755012669/500000000000000000000:ℚ) true)
private def leaf_adv350Common_50_5 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 1675118842972672955550740814898879736669820302874586949453513913124965540548456105303033848249768766739027102440983740915182021466034473161290463672281922942881090579267444811916798162987388855602557583637297990023764468503578179282440890268877060 (-575167825436362659813/125000000000000000000:ℚ) true)
private def leaf_adv350Common_50_6 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 1196076808713874859509558036237812836432150216708570878567901324986740318583789377180318557396842071604268304835724542012870641518343988447198437865241803007879659139072701978250243519870962195641101305279547807286255753467649923927361770048942213 (-1135579867612857537657/250000000000000000000:ℚ) true)
private def leaf_adv350Common_50_7 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 3250098877055000498091296567413810874834533900372190035339432609050568455706221469999965620079721186869787408583405742794837711649179505180734819097072525257228586343602697328232469052781001489107272818968556537227978733794177337271631027704856706 (-455354342011930581/100000000000000000:ℚ) true)
private def leaf_adv350Common_50_8 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 815118036943249303417492053022558269257425810080752317135972286302834748096264809465655429459270355705647369328540783705889772904737229143756709384699964347486463129105530695371499540390902084671344887060287711162903779097689582375683950414316038 (-444799268025124314909/100000000000000000000:ℚ) true)
private def leaf_adv350Common_50_9 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 1831820594293359950820080506372095773136447342592399827325108368576828227967456293585672165671723707913600417416765377144521818394616268839692743158764930317465180755455995393748655954585153673403644525657667439357215660877291149092409356854694016 (-1158783616574693024169/250000000000000000000:ℚ) true)
private def leaf_adv350Common_50_10 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 2141243526740687037276642594030464203008466057646577205721088585685209830500021368464735740700045106567693353890394572471649079718457255226534908102110643877790120499392389858028543963150435010165665047747078217000450721511603436489548593371328640 (-2201381494970106831/500000000000000000:ℚ) true)
private def leaf_adv350Common_50_11 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 2482318429729777318188124462895375419754493620763277870194516936535390949323556987057977442152538359941418477953123881015589060597798370158742941971435683332204539347671872685335601740517132675903506275780997506550207372855702619176804672012771458 (-22223201550645879/5000000000000000:ℚ) true)
private def leaf_adv350Common_50_12 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 313750422438984459086388813193200684292514120374134013245982234489655956303753954947461807312480041642477896179916322985120891426430785127979571136497611144623198353188291444030299450302132350548139845381205305506700937822318619103659199000838662 (-1137468492374808777297/250000000000000000000:ℚ) true)

private def tree_adv350Common_50 : ChartTree 59 7 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.leaf leaf_adv350Common_50_0)
        (.split 0 false
          (.leaf leaf_adv350Common_50_1)
          (.leaf leaf_adv350Common_50_2)))
      (.split 2 true
        (.split 1 false
          (.leaf leaf_adv350Common_50_3)
          (.leaf leaf_adv350Common_50_4))
        (.leaf leaf_adv350Common_50_5)))
    (.split 1 false
      (.leaf leaf_adv350Common_50_6)
      (.split 2 false
        (.split 2 true
          (.leaf leaf_adv350Common_50_7)
          (.leaf leaf_adv350Common_50_8))
        (.split 2 true
          (.split 0 true
            (.split 0 false
              (.leaf leaf_adv350Common_50_9)
              (.leaf leaf_adv350Common_50_10))
            (.leaf leaf_adv350Common_50_11))
          (.leaf leaf_adv350Common_50_12))))

private theorem support_adv350Common_50 : ∀ j, ((model_adv350Common_50.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_50_0_valid : leaf_adv350Common_50_0.Valid model_adv350Common_50 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_50) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false) leaf_adv350Common_50_0 (by decide +kernel)
private theorem leaf_adv350Common_50_1_valid : leaf_adv350Common_50_1.Valid model_adv350Common_50 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_50) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv350Common_50_1 (by decide +kernel)
private theorem leaf_adv350Common_50_2_valid : leaf_adv350Common_50_2.Valid model_adv350Common_50 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_50) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv350Common_50_2 (by decide +kernel)
private theorem leaf_adv350Common_50_3_valid : leaf_adv350Common_50_3.Valid model_adv350Common_50 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_50) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false) leaf_adv350Common_50_3 (by decide +kernel)
private theorem leaf_adv350Common_50_4_valid : leaf_adv350Common_50_4.Valid model_adv350Common_50 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_50) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_adv350Common_50_4 (by decide +kernel)
private theorem leaf_adv350Common_50_5_valid : leaf_adv350Common_50_5.Valid model_adv350Common_50 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_50) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true true) leaf_adv350Common_50_5 (by decide +kernel)
private theorem leaf_adv350Common_50_6_valid : leaf_adv350Common_50_6.Valid model_adv350Common_50 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_50) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false) leaf_adv350Common_50_6 (by decide +kernel)
private theorem leaf_adv350Common_50_7_valid : leaf_adv350Common_50_7.Valid model_adv350Common_50 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_50) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false) leaf_adv350Common_50_7 (by decide +kernel)
private theorem leaf_adv350Common_50_8_valid : leaf_adv350Common_50_8.Valid model_adv350Common_50 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_50) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true true) leaf_adv350Common_50_8 (by decide +kernel)
private theorem leaf_adv350Common_50_9_valid : leaf_adv350Common_50_9.Valid model_adv350Common_50 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_50) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false false) leaf_adv350Common_50_9 (by decide +kernel)
private theorem leaf_adv350Common_50_10_valid : leaf_adv350Common_50_10.Valid model_adv350Common_50 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_50) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false true) leaf_adv350Common_50_10 (by decide +kernel)
private theorem leaf_adv350Common_50_11_valid : leaf_adv350Common_50_11.Valid model_adv350Common_50 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_50) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true) leaf_adv350Common_50_11 (by decide +kernel)
private theorem leaf_adv350Common_50_12_valid : leaf_adv350Common_50_12.Valid model_adv350Common_50 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_50) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true) leaf_adv350Common_50_12 (by decide +kernel)

private theorem valid_adv350Common_50 : tree_adv350Common_50.Valid model_adv350Common_50 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350Common_50_0_valid,⟨leaf_adv350Common_50_1_valid,leaf_adv350Common_50_2_valid⟩⟩,⟨⟨leaf_adv350Common_50_3_valid,leaf_adv350Common_50_4_valid⟩,leaf_adv350Common_50_5_valid⟩⟩,⟨leaf_adv350Common_50_6_valid,⟨⟨leaf_adv350Common_50_7_valid,leaf_adv350Common_50_8_valid⟩,⟨⟨⟨leaf_adv350Common_50_9_valid,leaf_adv350Common_50_10_valid⟩,leaf_adv350Common_50_11_valid⟩,leaf_adv350Common_50_12_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350Common_50 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_50.orders model_adv350Common_50.signs := by
    simpa only [model_adv350Common_50,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_50.orders model_adv350Common_50.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_50.orders model_adv350Common_50.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_50.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_50_0_valid
    · exact cap_adv350Common_50_1_valid
    · exact cap_adv350Common_50_2_valid
    · exact cap_adv350Common_50_3_valid
    · exact cap_adv350Common_50_4_valid
    · exact cap_adv350Common_50_5_valid
    · exact cap_adv350Common_50_6_valid
  have hExtra : model_adv350Common_50.extra.eval (chartPoint p X)≤model_adv350Common_50.extra.bound := by
    simp only [model_adv350Common_50,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_50.signs i (model_adv350Common_50.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_50 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_50,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_50 valid_adv350Common_50
private def model_adv350Common_51 : ChartReplay 64 44 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 56259628914464436422040789424965599392948030567825777614121559250910920412405314810662794823776536551358413266146677659900284678083639529116695980819857466943473925498797345248892315868885196920755757689297615647573029939231007830733628223484634259002576310551333932457350837839561987118909927408990668527752035350186886310242873762429031447339918727254425205037492363923298080910999578741395358790620748316809689698718171507079921016846373175259586875664343322342338225640357664226566373293284116790459826490497220581475410038609048735553138679162382690241475218358854078190986186804557340033597920929613001579733988741661836611728901075584165224057392094150227752266976522237675933129406034453546984960841779412554827407848168266037577001903887016322848306481940894400366067611669489534128181997823566381717930614112249955167014418493758545240671554240343244906434987978505494862678896137888294840789134893058049273361160460398906478154416601155946739493819323069842424258976052777909183036233831492366441021298393672096349814355311170782910711530121087915908452155906745652036862486892725228885002997939067848727408690050210625054276921 j.val
  caps := ![cap_adv350Common_50_1,cap_adv350Common_50_3,cap_adv350Common_50_4,cap_adv350Common_50_2,cap_adv350Common_50_5,cap_adv350Common_50_6]
  extra := asRow 0 0

private def leaf_adv350Common_51_0 : ReplayLeaf 44 6 := (decodeReplayLeaf 16 267617894819761958527345580012629288568515834321878015766674665924327257326313736062090673949267890598274906051765690894387839511064062989715389330439773533175223874608185870704042754255608253101312829927438653453428402693240375251079794359218432 (-559814286170023076967/125000000000000000000:ℚ) true)
private def leaf_adv350Common_51_1 : ReplayLeaf 44 6 := (decodeReplayLeaf 16 1071381526671011164265880289846873215855583751993085232099730229150626539670729023072609923900184581018846071142755641620693198214073675608298597222874071659894913651196973010561335452080440107931042444538559774490781785387443763684884171917844610 (-1130461698702455062461/250000000000000000000:ℚ) true)
private def leaf_adv350Common_51_2 : ReplayLeaf 44 6 := (decodeReplayLeaf 16 408225377476369309705985696274154873571695261350624810076716299892997637637447467349325183656891610428226058169188104363932662823744592242124485260819937289261835384597450378528338782354362062534991695121396320453797617597097628727451997887234304 (-17875991039887728969/3906250000000000000:ℚ) true)
private def leaf_adv350Common_51_3 : ReplayLeaf 44 6 := (decodeReplayLeaf 16 276916180477099048928171512958613562173032650644738679252574477592136317638294167729967437484121190613055348207440745737008321945724379229943119866388992986625679060808840992036194323147821763438882609784997739590825765030980410873553536067457152 (-11235118668312195033/2500000000000000000:ℚ) true)
private def leaf_adv350Common_51_4 : ReplayLeaf 44 6 := (decodeReplayLeaf 16 3835480946861208464672690460709647376070837194711747619232117853934593292665155855082399046166577178189291118183449039912416014130887893986409237943772872714043156840669784247366977542641033159153392034022699181675116995864342358567440824884183170 (-276098818944613479/62500000000000000:ℚ) true)
private def leaf_adv350Common_51_5 : ReplayLeaf 44 6 := (decodeReplayLeaf 16 1856471514337637728686994608776494135737973516388903237910429686706425714001572627350313100967122139182862931154856689251989927440273026211711638844257571065859409080658061487347324090178821631002747705061954287637448402420002219572592198466785410 (-2310519465214474093893/500000000000000000000:ℚ) true)
private def leaf_adv350Common_51_6 : ReplayLeaf 44 6 := (decodeReplayLeaf 16 3371084294661633783574058538978879010305314954086768854348656371178488680440384540346135058527539242268123050264532130428919797679623794867122847681556602860100092273402701284814372784416959714973494183253162092096926021193411568890671334557085826 (-2230668272088263903667/500000000000000000000:ℚ) true)
private def leaf_adv350Common_51_7 : ReplayLeaf 44 6 := (decodeReplayLeaf 16 1462562885505869150938234459928567861412451861036325138289189547006056229001745289308782186458140934526608433941903627790074448453490466821764152524922468794624172710081353598363886556875564490316531169584880139435536187773791575740828976105701506 (-1158817691355380783391/250000000000000000000:ℚ) true)
private def leaf_adv350Common_51_8 : ReplayLeaf 44 6 := (decodeReplayLeaf 16 3698658942882623031874319348159370511656739369963474310277954431261646353992170184983787669383661883003451526510310172580583406946200315918420701758751553804149747483236364855143100447099411290988279198838664532691027148348057569440700262907596930 (-532499250432299931/125000000000000000:ℚ) true)

private def tree_adv350Common_51 : ChartTree 44 6 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv350Common_51_0)
          (.leaf leaf_adv350Common_51_1))
        (.split 0 false
          (.leaf leaf_adv350Common_51_2)
          (.leaf leaf_adv350Common_51_3)))
      (.split 1 false
        (.leaf leaf_adv350Common_51_4)
        (.leaf leaf_adv350Common_51_5)))
    (.split 0 true
      (.split 1 false
        (.leaf leaf_adv350Common_51_6)
        (.leaf leaf_adv350Common_51_7))
      (.leaf leaf_adv350Common_51_8))

private theorem support_adv350Common_51 : ∀ j, ((model_adv350Common_51.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_51_0_valid : leaf_adv350Common_51_0.Valid model_adv350Common_51 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_51) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_adv350Common_51_0 (by decide +kernel)
private theorem leaf_adv350Common_51_1_valid : leaf_adv350Common_51_1.Valid model_adv350Common_51 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_51) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv350Common_51_1 (by decide +kernel)
private theorem leaf_adv350Common_51_2_valid : leaf_adv350Common_51_2.Valid model_adv350Common_51 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_51) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv350Common_51_2 (by decide +kernel)
private theorem leaf_adv350Common_51_3_valid : leaf_adv350Common_51_3.Valid model_adv350Common_51 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_51) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv350Common_51_3 (by decide +kernel)
private theorem leaf_adv350Common_51_4_valid : leaf_adv350Common_51_4.Valid model_adv350Common_51 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_51) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false) leaf_adv350Common_51_4 (by decide +kernel)
private theorem leaf_adv350Common_51_5_valid : leaf_adv350Common_51_5.Valid model_adv350Common_51 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_51) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true) leaf_adv350Common_51_5 (by decide +kernel)
private theorem leaf_adv350Common_51_6_valid : leaf_adv350Common_51_6.Valid model_adv350Common_51 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_51) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) leaf_adv350Common_51_6 (by decide +kernel)
private theorem leaf_adv350Common_51_7_valid : leaf_adv350Common_51_7.Valid model_adv350Common_51 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_51) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true) leaf_adv350Common_51_7 (by decide +kernel)
private theorem leaf_adv350Common_51_8_valid : leaf_adv350Common_51_8.Valid model_adv350Common_51 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_51) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) leaf_adv350Common_51_8 (by decide +kernel)

private theorem valid_adv350Common_51 : tree_adv350Common_51.Valid model_adv350Common_51 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_51_0_valid,leaf_adv350Common_51_1_valid⟩,⟨leaf_adv350Common_51_2_valid,leaf_adv350Common_51_3_valid⟩⟩,⟨leaf_adv350Common_51_4_valid,leaf_adv350Common_51_5_valid⟩⟩,⟨⟨leaf_adv350Common_51_6_valid,leaf_adv350Common_51_7_valid⟩,leaf_adv350Common_51_8_valid⟩⟩

theorem middlePrimal_replay_adv350Common_51 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_51.orders model_adv350Common_51.signs := by
    simpa only [model_adv350Common_51,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_51.orders model_adv350Common_51.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_51.orders model_adv350Common_51.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_51.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_50_1_valid
    · exact cap_adv350Common_50_3_valid
    · exact cap_adv350Common_50_4_valid
    · exact cap_adv350Common_50_2_valid
    · exact cap_adv350Common_50_5_valid
    · exact cap_adv350Common_50_6_valid
  have hExtra : model_adv350Common_51.extra.eval (chartPoint p X)≤model_adv350Common_51.extra.bound := by
    simp only [model_adv350Common_51,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_51.signs i (model_adv350Common_51.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_51 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_51,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_51 valid_adv350Common_51
private def cap_adv350Common_52_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_52_5_valid : cap_adv350Common_52_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_52_5) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_52_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(10483721/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_52_6_valid : cap_adv350Common_52_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_52_6) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_52 : ChartReplay 64 46 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 364765402355294041629157354867125046226518218459479505273278110610371330115691966542180722988504027083184482410400198750481511861770996890267548496200548720476998678944301342025071246873607447268027032540902313334739124562001716009126683886994108532212619488997886566908811439522754214773945563508979910855157841448790295742232133089331974684881394444557478250758932525459775887657310627655258968112983328860704451772287168585141817729399267276165380743540727534788785789278988284556391598192714411038560128809344431067176614909761718126646975732740995936585910314990915325242076975851924763090312761368564134920378494735671358630056722052289105158319908126173855084454041468031669643297023235741013517438047694501902035800027157711921799214956224862821146861377501013866908558133390888140171791088844086078256672352937903606527913207505025278104834036057487308124526181578222670002409971452539853110680262635515958097757697278916966694254755020181113201766458413365371987712733952280424684989670740271104540265622534138499798199151780315694263389466505519427428841047252170237717267331525629928030696683181268611948763362360426825018575561185146217482479569597315849109174137112449484767177 j.val
  caps := ![cap_adv350Common_50_1,cap_adv350Common_50_3,cap_adv350Common_50_4,cap_adv350Common_50_5,cap_adv350Common_50_6,cap_adv350Common_52_5,cap_adv350Common_52_6]
  extra := asRow 0 0

private def leaf_adv350Common_52_0 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 233321535616734757141946680932965371576395716681984410301543634592500669811527052720426848284971872638309298577046044298977269459355500587285638636294352914498685974941601613490556585724928582219944668907730922471450407391849112425408841733067008 (-56010284285505567879/12500000000000000000:ℚ) true)
private def leaf_adv350Common_52_1 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 1256558460594821402828294842935775672830170664694181376465127071990117805171202901482439194077999861645616881174321369530077167796513836472018895459553673709137253916116393466722263267301100340140440035971483033096331887716768342253886676215230594 (-8831789257340300571/1953125000000000000:ℚ) true)
private def leaf_adv350Common_52_2 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 955981013949748356110689807531847697299416525053654444221107811778916914837367041709874910477707372183739365151942978954995896958690766278077764327127487210000719384574438934718101730662022548547629288718466468027785363359118865356486985202630913 (-71656183756456289673/15625000000000000000:ℚ) true)
private def leaf_adv350Common_52_3 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 235624579242284318146430837544477882857696947958045385876270018812096371918461377149070988521025561137756807912258824292780068131656821646918599114801276170876408917387217940017322682307781300977045991774819080026684165899582260877919377404866817 (-1125432452980739351763/250000000000000000000:ℚ) true)
private def leaf_adv350Common_52_4 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 3945919441014085043775398601300259597420805237214564610403416609780612912213263455633933937435023962456515185377139197527639426521655374416667335682471086975913210603541188870316337439716701856641776743381091525248035489667544647841531191077744770 (-46192163246780313/10000000000000000:ℚ) true)
private def leaf_adv350Common_52_5 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 1644755518313926101132477501946650184208068163049665876675554523635829556798875122970568839418593739420783073492001834554674605761158166739179813584497367543600512250394378509482221036943221595203161345075353355794377161457234103975077406251847809 (-2255813058626601874269/500000000000000000000:ℚ) true)
private def leaf_adv350Common_52_6 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 2074425906708072751143529711574196854644698639890499795382440638714646617148787725378746065178422882456107329626850345950156355008671721514828126584235627144742044597868475453522025487596379843980408705481445499721646985215612426718558999238770948 (-1153071459045993149151/250000000000000000000:ℚ) true)
private def leaf_adv350Common_52_7 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 1537407023724336719580257668912535317046465919175079537663857115222831144964597864825798707753437348064476443295819887901156723526774253395012067354949030823131597042314826210359610698300921536238194156947853740187064301163657521555639814657130756 (-2315406475546120653453/500000000000000000000:ℚ) true)
private def leaf_adv350Common_52_8 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 3816493932045172082403166563910425936115619122338453089912994858339413538466855929760603355917141071265499019303349976523746818175341865422117389949774889488247185413479774075749595005709368026213962911492908659046366419320356130577639477093470337 (-554772663329642367/125000000000000000:ℚ) true)
private def leaf_adv350Common_52_9 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 3547357293469176798856371803775227412552561845097071467602718260534954816115596974858976348971411567567565313656837731055789199326523134646791221091244872350257857848978098845389214951765021858060445181722995843997721260017083625398004274130346113 (-1021432424945479653/250000000000000000:ℚ) true)

private def tree_adv350Common_52 : ChartTree 46 7 :=
  .split 0 true
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_adv350Common_52_0)
          (.leaf leaf_adv350Common_52_1))
        (.split 1 false
          (.leaf leaf_adv350Common_52_2)
          (.leaf leaf_adv350Common_52_3)))
      (.leaf leaf_adv350Common_52_4))
    (.split 0 false
      (.leaf leaf_adv350Common_52_5)
      (.split 1 true
        (.split 2 false
          (.leaf leaf_adv350Common_52_6)
          (.split 1 false
            (.leaf leaf_adv350Common_52_7)
            (.leaf leaf_adv350Common_52_8)))
        (.leaf leaf_adv350Common_52_9)))

private theorem support_adv350Common_52 : ∀ j, ((model_adv350Common_52.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_52_0_valid : leaf_adv350Common_52_0.Valid model_adv350Common_52 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_52) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_adv350Common_52_0 (by decide +kernel)
private theorem leaf_adv350Common_52_1_valid : leaf_adv350Common_52_1.Valid model_adv350Common_52 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_52) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv350Common_52_1 (by decide +kernel)
private theorem leaf_adv350Common_52_2_valid : leaf_adv350Common_52_2.Valid model_adv350Common_52 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_52) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_adv350Common_52_2 (by decide +kernel)
private theorem leaf_adv350Common_52_3_valid : leaf_adv350Common_52_3.Valid model_adv350Common_52 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_52) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) leaf_adv350Common_52_3 (by decide +kernel)
private theorem leaf_adv350Common_52_4_valid : leaf_adv350Common_52_4.Valid model_adv350Common_52 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_52) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) leaf_adv350Common_52_4 (by decide +kernel)
private theorem leaf_adv350Common_52_5_valid : leaf_adv350Common_52_5.Valid model_adv350Common_52 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_52) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false false) leaf_adv350Common_52_5 (by decide +kernel)
private theorem leaf_adv350Common_52_6_valid : leaf_adv350Common_52_6.Valid model_adv350Common_52 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_52) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_adv350Common_52_6 (by decide +kernel)
private theorem leaf_adv350Common_52_7_valid : leaf_adv350Common_52_7.Valid model_adv350Common_52 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_52) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false false) leaf_adv350Common_52_7 (by decide +kernel)
private theorem leaf_adv350Common_52_8_valid : leaf_adv350Common_52_8.Valid model_adv350Common_52 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_52) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false true) leaf_adv350Common_52_8 (by decide +kernel)
private theorem leaf_adv350Common_52_9_valid : leaf_adv350Common_52_9.Valid model_adv350Common_52 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_52) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 true true) leaf_adv350Common_52_9 (by decide +kernel)

private theorem valid_adv350Common_52 : tree_adv350Common_52.Valid model_adv350Common_52 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_52_0_valid,leaf_adv350Common_52_1_valid⟩,⟨leaf_adv350Common_52_2_valid,leaf_adv350Common_52_3_valid⟩⟩,leaf_adv350Common_52_4_valid⟩,⟨leaf_adv350Common_52_5_valid,⟨⟨leaf_adv350Common_52_6_valid,⟨leaf_adv350Common_52_7_valid,leaf_adv350Common_52_8_valid⟩⟩,leaf_adv350Common_52_9_valid⟩⟩⟩

theorem middlePrimal_replay_adv350Common_52 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_52.orders model_adv350Common_52.signs := by
    simpa only [model_adv350Common_52,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_52.orders model_adv350Common_52.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_52.orders model_adv350Common_52.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_52.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_50_1_valid
    · exact cap_adv350Common_50_3_valid
    · exact cap_adv350Common_50_4_valid
    · exact cap_adv350Common_50_5_valid
    · exact cap_adv350Common_50_6_valid
    · exact cap_adv350Common_52_5_valid
    · exact cap_adv350Common_52_6_valid
  have hExtra : model_adv350Common_52.extra.eval (chartPoint p X)≤model_adv350Common_52.extra.bound := by
    simp only [model_adv350Common_52,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_52.signs i (model_adv350Common_52.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_52 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_52,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_52 valid_adv350Common_52
private def model_adv350Common_53 : ChartReplay 64 15 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 7943085392477521558776312996648072070997624757464887367599822214169879909828584888067306690604582780132555711846828988305518377943761359204872243577692237404312928275884024328421208010198934311787419221612148908985065176280930931528298508117838462862505747047637979690880007907078253194347780059693478869750699324376214154938396011550666559218056263366896395857390959286671378829177385904 j.val
  caps := ![cap_adv350Common_50_0,cap_adv350Common_50_1,cap_adv350Common_50_2,cap_adv350Common_50_5,cap_adv350Common_52_6,cap_adv350Common_50_4]
  extra := asRow 0 0

private def leaf_adv350Common_53_0 : ReplayLeaf 15 6 := (decodeReplayLeaf 16 317730575882128441514737049530636532633355278004037749043832657849604196130171879091268206642919808653898028439158391900610845318474028787902234674710081409727672205045338810925852944476571563854170621371438121473835263133161932295382491741221120 (-115509298909362122169/25000000000000000000:ℚ) true)
private def leaf_adv350Common_53_1 : ReplayLeaf 15 6 := (decodeReplayLeaf 16 2977102395811898512601605222893744161766895700549090954562426004117417529030300172759667905169165470924594056112794457571264148200081721462516270177112746128098822279289944381922520933472095489815522374971142867099717366917368597832871610287755394 (-217575121988657476377/50000000000000000000:ℚ) true)
private def leaf_adv350Common_53_2 : ReplayLeaf 15 6 := (decodeReplayLeaf 16 2305150380219278343266007450381906724071859496067215098502134472221439506803712353133935477825521943996453362409909216030312820791942819932092236191425601973901009135205972404652057251844839437545455299584319442448216824929823860674041031597252738 (-287503753677877375191/62500000000000000000:ℚ) true)
private def leaf_adv350Common_53_3 : ReplayLeaf 15 6 := (decodeReplayLeaf 16 3595696725490231663374641279596722649610333141762434507441134723947372972534926859964304467953163292439279508955875073510343031218348712438290039646061502348682145965592304899156982213184701528778035438535686001334235206975341980074765191425482882 (-114192018254056246041/25000000000000000000:ℚ) true)

private def tree_adv350Common_53 : ChartTree 15 6 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.leaf leaf_adv350Common_53_0)
        (.leaf leaf_adv350Common_53_1))
      (.leaf leaf_adv350Common_53_2))
    (.leaf leaf_adv350Common_53_3)

private theorem support_adv350Common_53 : ∀ j, ((model_adv350Common_53.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_53_0_valid : leaf_adv350Common_53_0.Valid model_adv350Common_53 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_53) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false) leaf_adv350Common_53_0 (by decide +kernel)
private theorem leaf_adv350Common_53_1_valid : leaf_adv350Common_53_1.Valid model_adv350Common_53 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_53) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_adv350Common_53_1 (by decide +kernel)
private theorem leaf_adv350Common_53_2_valid : leaf_adv350Common_53_2.Valid model_adv350Common_53 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_53) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true) leaf_adv350Common_53_2 (by decide +kernel)
private theorem leaf_adv350Common_53_3_valid : leaf_adv350Common_53_3.Valid model_adv350Common_53 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_53) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv350Common_53_3 (by decide +kernel)

private theorem valid_adv350Common_53 : tree_adv350Common_53.Valid model_adv350Common_53 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350Common_53_0_valid,leaf_adv350Common_53_1_valid⟩,leaf_adv350Common_53_2_valid⟩,leaf_adv350Common_53_3_valid⟩

theorem middlePrimal_replay_adv350Common_53 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_53.orders model_adv350Common_53.signs := by
    simpa only [model_adv350Common_53,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_53.orders model_adv350Common_53.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_53.orders model_adv350Common_53.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_53.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_50_0_valid
    · exact cap_adv350Common_50_1_valid
    · exact cap_adv350Common_50_2_valid
    · exact cap_adv350Common_50_5_valid
    · exact cap_adv350Common_52_6_valid
    · exact cap_adv350Common_50_4_valid
  have hExtra : model_adv350Common_53.extra.eval (chartPoint p X)≤model_adv350Common_53.extra.bound := by
    simp only [model_adv350Common_53,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_53.signs i (model_adv350Common_53.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_53 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_53,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_53 valid_adv350Common_53
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (7/2 : ℝ)≤p) (hb : p≤(15/4 : ℝ))
    (i : Fin 4) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 4 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]]]
    let S : Fin 4 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,true,false]],![![true,true,true],![true,true,false],![false,true,false]],![![true,true,true],![true,true,false],![true,false,false]],![![true,true,true],![true,true,false],![false,false,false]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350Common_50 p ha hb X h
  · exact middlePrimal_replay_adv350Common_51 p ha hb X h
  · exact middlePrimal_replay_adv350Common_52 p ha hb X h
  · exact middlePrimal_replay_adv350Common_53 p ha hb X h

#print axioms solution
