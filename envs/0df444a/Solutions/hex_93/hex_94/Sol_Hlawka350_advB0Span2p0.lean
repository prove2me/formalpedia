-- Prove2me | solution 1 for Hlawka350.advB0Span2p0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:44:43.982919+00:00
-- url     : https://prove2.me/submissions/7abe1900-0108-49fb-bc54-2da1d91bf337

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
private def cap_adv350B0Span2_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_0_0_valid : cap_adv350B0Span2_0_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_0_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_0_1_valid : cap_adv350B0Span2_0_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_0_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_0_2_valid : cap_adv350B0Span2_0_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_0_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_0_3_valid : cap_adv350B0Span2_0_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_0_3) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_0_4_valid : cap_adv350B0Span2_0_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_0_4) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_0_5_valid : cap_adv350B0Span2_0_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_0_5) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_0_6_valid : cap_adv350B0Span2_0_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_0_6) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_0_7_valid : cap_adv350B0Span2_0_7.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_0_7) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B0Span2_0 : ChartReplay 64 101 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 40462089696592762148699487719080642457061814466282956111112461802309779111437393985381323004323605164845811921189542824936389659641548316915641414673051430633060978184949126023196948395469875290079110066145877130274581534829078935700333862028005028745819534190646349711252111813415411543101603312231491305077940724189180805461193398775909337341929793370686971144751607879889667852296224142680592940040108300222582475885527804304359766698669035248765424795346234541215007078006906117927890682015766257155088525543219962743773999828762653190313807754498228251264937745912742216737313877683881067522802104905211581643027059549643931432520375767153360740388784370036454288105668634910317123370101260378071838758353105593437558587405275875338983672187345079597052193973225706281070493810724098075990494498019128264073987758057117135959221690583639838801855483033590471964782308185855021679581358230263634601594182514183938425593919685128670291306911766614744931943198451327265165688821860331679917630214253688007605162109555535448438380540160091022882646650822009172138860591176074139928113139535414605289380803415094844279117508507244646776902301257670425820344845180960363258924722734672405632783330915404152338166174872687724757839526039406371676349417722977596200591084656020567819062577936095639777945897078121134119504772970057707131594269327319651311902452471410164249590925552981749869450808998537381102420356976748383149673258853425267230638295187196409135051541002184757950566936915002855003461438091724418918583035160578818167905133309116614224694438770085520640019276617861297413234691555307350861696419974136454826947783983982672615736621234564326411258303706518290950263389318983378095451083943301973423787910138803624517633346906577093566623916735973502853757280237820506017369111013756972914931215028316487228164916671470609889134691916879677986962060510630205680931991701421152440654324153395848760370650264421100106222476764102988336982681644419891166138560926895235463878933091338808162841442078328560524286769338446928757383429061442703751853201238843084952281477304323642843426855575154971115603711256304880210991884730807998404755739556179862931222480753279439719363806531041613208338928667527226953905267117772774836178004468727581745601823894105558962958913341818853005968219972426196009760315702200976886234312161478895703332967989248786049226181202957988505067715518914939015100170751504054325070875973019155918725584977340440690580573132731268933641932626311297711301529446034485022956027126720406514425400774747160072679401322184294804006903298100939083148393090586896082141400446971451024158 j.val
  caps := ![cap_adv350B0Span2_0_0,cap_adv350B0Span2_0_1,cap_adv350B0Span2_0_2,cap_adv350B0Span2_0_3,cap_adv350B0Span2_0_4,cap_adv350B0Span2_0_5,cap_adv350B0Span2_0_6,cap_adv350B0Span2_0_7]
  extra := asRow 0 0

private def leaf_adv350B0Span2_0_0 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 424418207728784413438329531420113599411468379205217299809726785753143019746151966820484868450039230775790938684337174577199592209629915968228764884815419896938940814091846726462016974331717041393249410723764586965378317249418016784422756447215872 (-578812395259253169873/125000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_0_1 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 696144640597875565628792154720891084734784415053513349466062284133624418114244933896641818317700486733277688955404096582364055687522991340950433820777943598999680222894333564473464670931036681690585217506815211111357351443655462003996919305531648 (-227314282120152074103/50000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_0_2 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 1152218178203990707958760011018182242008166877996858507790408080341362929278896595967002416728991987922079481277045988721677755770504118849329166867542167695760570746939752682898751818805643952601711297685276290718818534580465801450702803736744196 (-1158582070874153269089/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_0_3 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 2254771004626526559893414490066348284277275758474431096738858781003260208697899239194722943816646487674693396748563709517569570229111053441317925595909606309563065189691921438175754069195780884943337274350547853837859976889308884319113077733171330 (-1099667388456141239979/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_0_4 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 543824556167531224407635355601133133089230957849711163599359115438572600678692321695002894783835649732744231435716664558543280630215215793505416891476764129207300112398029741009036981243738900598215267937385017230091978396431369815652071873151232 (-577428417530755925091/125000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_0_5 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 1015516224532128174893708340802231570179950925999713425056715511221495607410525503010755469160406801909980218535472835881300225118946975553696868992010279787880375870060847498404686175362564975494091683399536911794138511264806949316181653465952516 (-115164908436603645723/25000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_0_6 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 829272147829743074327100036230578919725454363220650012977942794261165552936109746971730343705380875319264727149796127429056816118923358797025989899372133892809866558998887990387383694477946119496657289219186178004873586967292290693927817860558981 (-113569126172020413039/25000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_0_7 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 554880280378834822343406226665499846179372160905866969405472666191564119307861801068403657901619053981414059244368099694979879151753441372479058366397221084300563631169959465856371402229563976461161040811720109935448334147000710048735795282125056 (-2304284561139381194247/500000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_0_8 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 708125265295495400356480107297707527127641951570920481822554114019275256326537467967008714633585869734025671837070171555312298638447754828852080367925511711650083442799477504108370190163840083812687276356680847749087738962082808273622798316589316 (-462549126559647444237/100000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_0_9 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 456207862349814010769527218646025533914955185470834128162735494784165442789434513171944439590474621149899888353376080184440404345521805761407736319062488476150712277724622927142941656521198188244796240153675034423025433093484200898819087900663941 (-2284470870198653123097/500000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_0_10 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 549127294645279048582621463542152658129266723332238783481441654520039305819564502826389000936072450205140468540060022762396981858366272617578746991286742349801737745057106765708674868319499951737780357967175609622685098101860432796937883589698053 (-11485601115917083533/2500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_0_11 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 1070020991257390141165714738591017454149006859206479092577941525490809631337798560570342885459478309148929678154888042017197852074128389000986895090433364178806564055574138242616600029698134342165224065909302215747628440441882391677989646748197381 (-458760586871499466677/100000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_0_12 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 2024486099129264665785330566454264571929889945103152666297243962122643500249198475878744908258226832548747223558128689983556002387527484092229173300159216096994415124361746917017951394274829124737376852846325732750470140012970111462039348799508610 (-1143786494303844535473/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_0_13 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 1856100553940946203932161467523010255695996230010690364146226745381703159969927467842419658885744942369821319080649340336377982273557285343669672302035013690179737838764539059639420076452798649446354653802991397800239782788776944993740806961561730 (-114088765835272064907/25000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_0_14 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 699498443482162377083562648917602376889214787509513982419630733882353681704346496675290484666633271741075866363431636713786384290782323006661226511798666299647167808042597152298038799850015288274541855008092558714055485045906119429470751528624645 (-230854920627745250823/50000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_0_15 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 604556414871298857685519480324902503366173211312591760550522811031256426051272376851364598058011357438218311854160404741428314372178925829273947662543997127775381876252958293477403174073523824936389423821821888053405684661563261745578976816099845 (-2318275674557747634063/500000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_0_16 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 605844774238070691902775063218476951045072702422898636686157163574439631227173385144543200902044666542189478983270732161096907316594639679743231495400150464973139649602057541008000647207183978368820693232847624874567073514928912645353990323216641 (-23034681196197566157/5000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_0_17 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 1025767176704631621116260690695103323478370347949244373161604245859237637461611795394868729167131006533016957188913736546646273952599701226411692874074502965092902853951646049305294713521343818379802980153667889927053817368608644073862644891508997 (-287026692931903991403/62500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_0_18 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 1354470881260082444628334294026229051071770046790935768249141279484785491549745371766133003545483859948126806633212750637076267231825374466966087527694581255745528059885835360023646085459731394935470168703838457316164051036999616168852216510496898 (-2279537186270806884033/500000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_0_19 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 484732898779595020602586260917039065816725948954279186902455069003637582440672685824940877976313851114920412135042485940368716992285531427092604288581705956915906984637530087738548997209250313865464807895709252417756704097922920826339242142748929 (-229810204314969466647/50000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_0_20 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 389030091397030258552032999278744441369410220002854082415616825482179277454751447910770744124135684996025150014717164315970655692987322514314211982646489814749504839491244191125510080561488629855452380155465716182341681909487386285691357200310533 (-1155089065066533816951/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_0_21 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 611354195116306187378493586887514780650141649334809034742000463413869410243209909642307467432106155589917106822906924159877423209693263506103882191009271560663385356854251069294401901498064285732216393015578415082904220335532091357507928227963140 (-463819720968689254713/100000000000000000000:ℚ) true)

private def tree_adv350B0Span2_0 : ChartTree 101 8 :=
  .split 1 false
    (.split 2 false
      (.split 0 true
        (.split 1 true
          (.leaf leaf_adv350B0Span2_0_0)
          (.leaf leaf_adv350B0Span2_0_1))
        (.split 1 true
          (.leaf leaf_adv350B0Span2_0_2)
          (.leaf leaf_adv350B0Span2_0_3)))
      (.split 2 true
        (.split 1 true
          (.split 0 true
            (.leaf leaf_adv350B0Span2_0_4)
            (.leaf leaf_adv350B0Span2_0_5))
          (.leaf leaf_adv350B0Span2_0_6))
        (.split 1 true
          (.split 0 true
            (.leaf leaf_adv350B0Span2_0_7)
            (.leaf leaf_adv350B0Span2_0_8))
          (.leaf leaf_adv350B0Span2_0_9))))
    (.split 2 false
      (.split 1 true
        (.split 2 true
          (.leaf leaf_adv350B0Span2_0_10)
          (.leaf leaf_adv350B0Span2_0_11))
        (.split 2 true
          (.leaf leaf_adv350B0Span2_0_12)
          (.leaf leaf_adv350B0Span2_0_13)))
      (.split 1 true
        (.split 2 true
          (.leaf leaf_adv350B0Span2_0_14)
          (.leaf leaf_adv350B0Span2_0_15))
        (.split 2 true
          (.split 0 true
            (.split 0 false
              (.leaf leaf_adv350B0Span2_0_16)
              (.leaf leaf_adv350B0Span2_0_17))
            (.leaf leaf_adv350B0Span2_0_18))
          (.split 0 true
            (.split 0 false
              (.leaf leaf_adv350B0Span2_0_19)
              (.leaf leaf_adv350B0Span2_0_20))
            (.leaf leaf_adv350B0Span2_0_21)))))

private theorem support_adv350B0Span2_0 : ∀ j, ((model_adv350B0Span2_0.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_0_0_valid : leaf_adv350B0Span2_0_0.Valid model_adv350B0Span2_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false) leaf_adv350B0Span2_0_0 (by decide +kernel)
private theorem leaf_adv350B0Span2_0_1_valid : leaf_adv350B0Span2_0_1.Valid model_adv350B0Span2_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) leaf_adv350B0Span2_0_1 (by decide +kernel)
private theorem leaf_adv350B0Span2_0_2_valid : leaf_adv350B0Span2_0_2.Valid model_adv350B0Span2_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 true false) leaf_adv350B0Span2_0_2 (by decide +kernel)
private theorem leaf_adv350B0Span2_0_3_valid : leaf_adv350B0Span2_0_3.Valid model_adv350B0Span2_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 true true) leaf_adv350B0Span2_0_3 (by decide +kernel)
private theorem leaf_adv350B0Span2_0_4_valid : leaf_adv350B0Span2_0_4.Valid model_adv350B0Span2_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false) leaf_adv350B0Span2_0_4 (by decide +kernel)
private theorem leaf_adv350B0Span2_0_5_valid : leaf_adv350B0Span2_0_5.Valid model_adv350B0Span2_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true) leaf_adv350B0Span2_0_5 (by decide +kernel)
private theorem leaf_adv350B0Span2_0_6_valid : leaf_adv350B0Span2_0_6.Valid model_adv350B0Span2_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 1 true true) leaf_adv350B0Span2_0_6 (by decide +kernel)
private theorem leaf_adv350B0Span2_0_7_valid : leaf_adv350B0Span2_0_7.Valid model_adv350B0Span2_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false) leaf_adv350B0Span2_0_7 (by decide +kernel)
private theorem leaf_adv350B0Span2_0_8_valid : leaf_adv350B0Span2_0_8.Valid model_adv350B0Span2_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true true) leaf_adv350B0Span2_0_8 (by decide +kernel)
private theorem leaf_adv350B0Span2_0_9_valid : leaf_adv350B0Span2_0_9.Valid model_adv350B0Span2_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) leaf_adv350B0Span2_0_9 (by decide +kernel)
private theorem leaf_adv350B0Span2_0_10_valid : leaf_adv350B0Span2_0_10.Valid model_adv350B0Span2_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true false) leaf_adv350B0Span2_0_10 (by decide +kernel)
private theorem leaf_adv350B0Span2_0_11_valid : leaf_adv350B0Span2_0_11.Valid model_adv350B0Span2_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv350B0Span2_0_11 (by decide +kernel)
private theorem leaf_adv350B0Span2_0_12_valid : leaf_adv350B0Span2_0_12.Valid model_adv350B0Span2_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) leaf_adv350B0Span2_0_12 (by decide +kernel)
private theorem leaf_adv350B0Span2_0_13_valid : leaf_adv350B0Span2_0_13.Valid model_adv350B0Span2_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) leaf_adv350B0Span2_0_13 (by decide +kernel)
private theorem leaf_adv350B0Span2_0_14_valid : leaf_adv350B0Span2_0_14.Valid model_adv350B0Span2_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true false) leaf_adv350B0Span2_0_14 (by decide +kernel)
private theorem leaf_adv350B0Span2_0_15_valid : leaf_adv350B0Span2_0_15.Valid model_adv350B0Span2_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true) leaf_adv350B0Span2_0_15 (by decide +kernel)
private theorem leaf_adv350B0Span2_0_16_valid : leaf_adv350B0Span2_0_16.Valid model_adv350B0Span2_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 0 false false) leaf_adv350B0Span2_0_16 (by decide +kernel)
private theorem leaf_adv350B0Span2_0_17_valid : leaf_adv350B0Span2_0_17.Valid model_adv350B0Span2_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 0 false true) leaf_adv350B0Span2_0_17 (by decide +kernel)
private theorem leaf_adv350B0Span2_0_18_valid : leaf_adv350B0Span2_0_18.Valid model_adv350B0Span2_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) leaf_adv350B0Span2_0_18 (by decide +kernel)
private theorem leaf_adv350B0Span2_0_19_valid : leaf_adv350B0Span2_0_19.Valid model_adv350B0Span2_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false false) leaf_adv350B0Span2_0_19 (by decide +kernel)
private theorem leaf_adv350B0Span2_0_20_valid : leaf_adv350B0Span2_0_20.Valid model_adv350B0Span2_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true) leaf_adv350B0Span2_0_20 (by decide +kernel)
private theorem leaf_adv350B0Span2_0_21_valid : leaf_adv350B0Span2_0_21.Valid model_adv350B0Span2_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true) leaf_adv350B0Span2_0_21 (by decide +kernel)

private theorem valid_adv350B0Span2_0 : tree_adv350B0Span2_0.Valid model_adv350B0Span2_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B0Span2_0_0_valid,leaf_adv350B0Span2_0_1_valid⟩,⟨leaf_adv350B0Span2_0_2_valid,leaf_adv350B0Span2_0_3_valid⟩⟩,⟨⟨⟨leaf_adv350B0Span2_0_4_valid,leaf_adv350B0Span2_0_5_valid⟩,leaf_adv350B0Span2_0_6_valid⟩,⟨⟨leaf_adv350B0Span2_0_7_valid,leaf_adv350B0Span2_0_8_valid⟩,leaf_adv350B0Span2_0_9_valid⟩⟩⟩,⟨⟨⟨leaf_adv350B0Span2_0_10_valid,leaf_adv350B0Span2_0_11_valid⟩,⟨leaf_adv350B0Span2_0_12_valid,leaf_adv350B0Span2_0_13_valid⟩⟩,⟨⟨leaf_adv350B0Span2_0_14_valid,leaf_adv350B0Span2_0_15_valid⟩,⟨⟨⟨leaf_adv350B0Span2_0_16_valid,leaf_adv350B0Span2_0_17_valid⟩,leaf_adv350B0Span2_0_18_valid⟩,⟨⟨leaf_adv350B0Span2_0_19_valid,leaf_adv350B0Span2_0_20_valid⟩,leaf_adv350B0Span2_0_21_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B0Span2_0 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_0.orders model_adv350B0Span2_0.signs := by
    simpa only [model_adv350B0Span2_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_0.orders model_adv350B0Span2_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_0.orders model_adv350B0Span2_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_0.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B0Span2_0_0_valid
    · exact cap_adv350B0Span2_0_1_valid
    · exact cap_adv350B0Span2_0_2_valid
    · exact cap_adv350B0Span2_0_3_valid
    · exact cap_adv350B0Span2_0_4_valid
    · exact cap_adv350B0Span2_0_5_valid
    · exact cap_adv350B0Span2_0_6_valid
    · exact cap_adv350B0Span2_0_7_valid
  have hExtra : model_adv350B0Span2_0.extra.eval (chartPoint p X)≤model_adv350B0Span2_0.extra.bound := by
    simp only [model_adv350B0Span2_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_0.signs i (model_adv350B0Span2_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_0 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_0 valid_adv350B0Span2_0
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (7/2 : ℝ)≤p) (hb : p≤(71/20 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,2,0]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,false,false]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B0Span2_0 p ha hb X h

#print axioms solution
