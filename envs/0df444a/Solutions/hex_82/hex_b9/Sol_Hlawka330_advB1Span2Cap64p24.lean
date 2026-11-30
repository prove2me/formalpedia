-- Prove2me | solution 1 for Hlawka330.advB1Span2Cap64p24
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:07:46.614076+00:00
-- url     : https://prove2.me/submissions/a1dd6191-2d84-461c-bccb-e165a267c39e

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
private def cap_Hlawka330_advB1Span2Cap64p24_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(354013/6250000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p24_0_0_valid : cap_Hlawka330_advB1Span2Cap64p24_0_0.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p24_0_0) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p24_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(354013/6250000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p24_0_1_valid : cap_Hlawka330_advB1Span2Cap64p24_0_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p24_0_1) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p24_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(83119/1562500:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p24_0_2_valid : cap_Hlawka330_advB1Span2Cap64p24_0_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p24_0_2) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p24_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(40310071/100000000:ℚ),(83119/1562500:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p24_0_3_valid : cap_Hlawka330_advB1Span2Cap64p24_0_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p24_0_3) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p24_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(40310071/100000000:ℚ),(10962581/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p24_0_4_valid : cap_Hlawka330_advB1Span2Cap64p24_0_4.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p24_0_4) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p24_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3348060216633/5000000000000:ℚ),(9632677/25000000:ℚ),(9632677/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p24_0_5_valid : cap_Hlawka330_advB1Span2Cap64p24_0_5.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p24_0_5) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p24_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(10962581/50000000:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p24_0_6_valid : cap_Hlawka330_advB1Span2Cap64p24_0_6.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p24_0_6) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p24_0 : ChartReplay 128 57 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 182656974130684994860641671433869226548873523584836700183665312079207545301961623839764788854127984501193540111923414739585092174444036192754430422798746172302465276597097185104782854647502727546821089446344835968352872051269237578361276721048304111307431688465365173940385207758728760318730416685638735092267736881794214948495687463659739924201863473972003140325746894907618337115406165839360916080682351758419645599171900817804201799648507825687645539610248628884554968050512158265921065571566736969778232019738653091996477461755469171207524620586638509114449399369776762585331452154586393048218183263222535991235498437559854476299502742437578402859645541250688499045469833169336419064705476410401826692616790743577949078553463497101347351701657853695223491974205531778325956051534761774098520243140681572491301843911210072682508832697600501835522706826391698103179380626712329106334501912586129774801193359715674821305980200065097120553689174454258549361936191810784993259587369579713299507095606067860550930533166014394849299712536655739101094453804831575075114221012206314382491448299682934408399149745634962449741256594641519330025972134331725783564225996935863420958020264763724236527708745635590222675865522461790864405664871478423719964881943904413118603139200010144442734689483598333310242040244481568347429511926295206960837741555570657127767113862573759170068573591302597915450902155155022361261778107870524315560233345779753578159718757155991797678520506401190355 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p24_0_0,cap_Hlawka330_advB1Span2Cap64p24_0_1,cap_Hlawka330_advB1Span2Cap64p24_0_2,cap_Hlawka330_advB1Span2Cap64p24_0_3,cap_Hlawka330_advB1Span2Cap64p24_0_4,cap_Hlawka330_advB1Span2Cap64p24_0_5,cap_Hlawka330_advB1Span2Cap64p24_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p24_0_0 : ReplayLeaf 57 7 := (decodeReplayLeaf 16 226807875299203341944893772561314011391328849531520072296482113234614774102001696326029363415816272874540611700678369746729724174091221676803662691214073203779974264371878224487462264062008773262187018743046977864686444217652979962993899352768768 (-1697639152339581/400000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_0_1 : ReplayLeaf 57 7 := (decodeReplayLeaf 16 603451399854500406390786749440527496210500419096476233363608344260963942588850422907281507765536891784839425959397250862433973574359598898087015072334780296177043230872250248861781883745243658909733213502344964366173470090406157583643715190182017 (-2096495322287564811741/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_0_2 : ReplayLeaf 57 7 := (decodeReplayLeaf 16 841875763032072314091357163811548770869098407134700469837306808946484650355510360129058674384731088540053987074631295361881804709637003321200649729912577549148094071725572373469826410542389773435701015350663291065049708879177836297615158497775873 (-2149011981235994746563/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_0_3 : ReplayLeaf 57 7 := (decodeReplayLeaf 16 229079610513236363513373662278595374153130134834856442513214901364647336952748226386814458768332840520444941089675666571360655771451076625476600304903872267335007511928925829018004636163116980470801304083797182789280442654354111016449553536930048 (-264787084634465717379/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_0_4 : ReplayLeaf 57 7 := (decodeReplayLeaf 16 524245520648193599845698495127074522777896049886563543141585087578300898175138335281186798133165554741883025835215510250427899148829294588598518783250928422110549134031091584077359831481412468771796705876785429117266327736259228933672972995330177 (-130943949525455448261/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_0_5 : ReplayLeaf 57 7 := (decodeReplayLeaf 16 1818140042666257458627358997771235790402221937422082567829284430305492650504964209938719110694255300216556099548655254537336453571953021967597824240172921736724391591897067054233182652222240356505472493157647141766626233588871485911095442405544193 (-2134875330330186676827/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_0_6 : ReplayLeaf 57 7 := (decodeReplayLeaf 16 900274572045341992136645089796953251837228356993146478296441203854846213516418353260409685874909739180616465557183324823956402113248104102431519480993866484226022869612035012340676581928279212703032255331534246341939557800324161429632998563287299 (-2134644762060585454929/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_0_7 : ReplayLeaf 57 7 := (decodeReplayLeaf 16 1288626192255246904734806922845615910899981485431205443352815655127677050935117842763351244433845686760262740805143231979117501747164998586659120977206502606797731351884854054263380150004551719624470146852572920136819206203887610252594150046789893 (-428652056008239379113/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_0_8 : ReplayLeaf 57 7 := (decodeReplayLeaf 16 783004332448941139599323062484314283288586030000894728287259431639603353040164193367546118606538912792618330599012849819317208736516610358289942329631576635988346176119587364169443605240092148124444261263660270722499170536043047163933229469221124 (-268273541134085859993/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_0_9 : ReplayLeaf 57 7 := (decodeReplayLeaf 16 1234635618002326282154169583868158799998976205312601810975831276065230800205908071851621940222676522322019227789934083816837691632000572190478173707612619458297936775438205195113150681088444703573692876926381916988422742604242902141345114114187523 (-2108550432735673738191/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_0_10 : ReplayLeaf 57 7 := (decodeReplayLeaf 16 1328271653473875058605994391812102621271907876998099951544567704634815610980662145782058573720938737193733736535741994609007744955988333362936952474414126580187881549358782436478224296314588537157391922301865913223774241763281066235915315353497861 (-33071968858929892503/7812500000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_0_11 : ReplayLeaf 57 7 := (decodeReplayLeaf 16 2184337184922918388326193649686259994698152360006122187644601018129665868174255611167211452247947732412679647826575927181004730603396424273476410187199127122054325760965657151946333968775191536468775494650630097430803271613110672532352267744878852 (-521074894659116868501/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_0_12 : ReplayLeaf 57 7 := (decodeReplayLeaf 16 929149158294222085638062219920790135061036646669665872090074589815579235367398838122919261089231556444753203170752459657186847270550835529323810425505626619264753708607869777282434886640516348956298128351573305153580258529646718809861238033084675 (-264090291846989855103/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_0_13 : ReplayLeaf 57 7 := (decodeReplayLeaf 16 997167281394068521502954700852341946929892412273570220774360426582016991440799255099323602629315491608512362674109674528055738842871021433297189599731770522523317260736795210095126749327200205174649552462273742049460392835160795889337408234144005 (-2683677176844419409/625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_0_14 : ReplayLeaf 57 7 := (decodeReplayLeaf 16 2423821397738279852399183574369639069651161158846722902847179466974718957341478520093060329402356209941987690305232718391905287976625037569961093075131672456430837194928931394474442832201709180753074192101086815708522072752734021097509872572760324 (-517936977542545765947/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_0_15 : ReplayLeaf 57 7 := (decodeReplayLeaf 16 1863465297741267935907245414531623967899280312033360872710644877462874636755820487817082835092017849511306693865853241767537423429655353679723120322308836281557950447673005399916354617325001220151970749593727376704182709243606853691067306870243585 (-133320442510860155949/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_0_16 : ReplayLeaf 57 7 := (decodeReplayLeaf 16 1322931511602668396776738290782225576129852047387428405184467470766363389218984237353821530445264653514840853553051976727599041287996512549827581021405631150147702881164472124906504458464160408098819588690648455268142082389103466099943694946115844 (-534414728116854421959/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p24_0 : ChartTree 57 7 :=
  .split 1 true
    (.split 0 false
      (.split 2 false
        (.split 1 false
          (.split 0 true
            (.leaf leaf_Hlawka330_advB1Span2Cap64p24_0_0)
            (.leaf leaf_Hlawka330_advB1Span2Cap64p24_0_1))
          (.leaf leaf_Hlawka330_advB1Span2Cap64p24_0_2))
        (.split 1 false
          (.split 0 true
            (.leaf leaf_Hlawka330_advB1Span2Cap64p24_0_3)
            (.leaf leaf_Hlawka330_advB1Span2Cap64p24_0_4))
          (.leaf leaf_Hlawka330_advB1Span2Cap64p24_0_5)))
      (.split 2 false
        (.split 1 false
          (.split 0 true
            (.leaf leaf_Hlawka330_advB1Span2Cap64p24_0_6)
            (.leaf leaf_Hlawka330_advB1Span2Cap64p24_0_7))
          (.leaf leaf_Hlawka330_advB1Span2Cap64p24_0_8))
        (.split 2 true
          (.split 1 false
            (.split 0 true
              (.leaf leaf_Hlawka330_advB1Span2Cap64p24_0_9)
              (.leaf leaf_Hlawka330_advB1Span2Cap64p24_0_10))
            (.leaf leaf_Hlawka330_advB1Span2Cap64p24_0_11))
          (.split 1 false
            (.split 0 true
              (.leaf leaf_Hlawka330_advB1Span2Cap64p24_0_12)
              (.leaf leaf_Hlawka330_advB1Span2Cap64p24_0_13))
            (.leaf leaf_Hlawka330_advB1Span2Cap64p24_0_14)))))
    (.split 0 false
      (.leaf leaf_Hlawka330_advB1Span2Cap64p24_0_15)
      (.leaf leaf_Hlawka330_advB1Span2Cap64p24_0_16))

private theorem support_Hlawka330_advB1Span2Cap64p24_0 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p24_0.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p24_0_0_valid : leaf_Hlawka330_advB1Span2Cap64p24_0_0.Valid model_Hlawka330_advB1Span2Cap64p24_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false) leaf_Hlawka330_advB1Span2Cap64p24_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_0_1_valid : leaf_Hlawka330_advB1Span2Cap64p24_0_1.Valid model_Hlawka330_advB1Span2Cap64p24_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p24_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_0_2_valid : leaf_Hlawka330_advB1Span2Cap64p24_0_2.Valid model_Hlawka330_advB1Span2Cap64p24_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p24_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_0_3_valid : leaf_Hlawka330_advB1Span2Cap64p24_0_3.Valid model_Hlawka330_advB1Span2Cap64p24_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false) leaf_Hlawka330_advB1Span2Cap64p24_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_0_4_valid : leaf_Hlawka330_advB1Span2Cap64p24_0_4.Valid model_Hlawka330_advB1Span2Cap64p24_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p24_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_0_5_valid : leaf_Hlawka330_advB1Span2Cap64p24_0_5.Valid model_Hlawka330_advB1Span2Cap64p24_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p24_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_0_6_valid : leaf_Hlawka330_advB1Span2Cap64p24_0_6.Valid model_Hlawka330_advB1Span2Cap64p24_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 0 true false) leaf_Hlawka330_advB1Span2Cap64p24_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_0_7_valid : leaf_Hlawka330_advB1Span2Cap64p24_0_7.Valid model_Hlawka330_advB1Span2Cap64p24_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p24_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_0_8_valid : leaf_Hlawka330_advB1Span2Cap64p24_0_8.Valid model_Hlawka330_advB1Span2Cap64p24_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p24_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_0_9_valid : leaf_Hlawka330_advB1Span2Cap64p24_0_9.Valid model_Hlawka330_advB1Span2Cap64p24_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false) leaf_Hlawka330_advB1Span2Cap64p24_0_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_0_10_valid : leaf_Hlawka330_advB1Span2Cap64p24_0_10.Valid model_Hlawka330_advB1Span2Cap64p24_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p24_0_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_0_11_valid : leaf_Hlawka330_advB1Span2Cap64p24_0_11.Valid model_Hlawka330_advB1Span2Cap64p24_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p24_0_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_0_12_valid : leaf_Hlawka330_advB1Span2Cap64p24_0_12.Valid model_Hlawka330_advB1Span2Cap64p24_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 true false) leaf_Hlawka330_advB1Span2Cap64p24_0_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_0_13_valid : leaf_Hlawka330_advB1Span2Cap64p24_0_13.Valid model_Hlawka330_advB1Span2Cap64p24_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p24_0_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_0_14_valid : leaf_Hlawka330_advB1Span2Cap64p24_0_14.Valid model_Hlawka330_advB1Span2Cap64p24_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p24_0_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_0_15_valid : leaf_Hlawka330_advB1Span2Cap64p24_0_15.Valid model_Hlawka330_advB1Span2Cap64p24_0 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p24_0_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_0_16_valid : leaf_Hlawka330_advB1Span2Cap64p24_0_16.Valid model_Hlawka330_advB1Span2Cap64p24_0 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p24_0_16 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p24_0 : tree_Hlawka330_advB1Span2Cap64p24_0.Valid model_Hlawka330_advB1Span2Cap64p24_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p24_0_0_valid,leaf_Hlawka330_advB1Span2Cap64p24_0_1_valid⟩,leaf_Hlawka330_advB1Span2Cap64p24_0_2_valid⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p24_0_3_valid,leaf_Hlawka330_advB1Span2Cap64p24_0_4_valid⟩,leaf_Hlawka330_advB1Span2Cap64p24_0_5_valid⟩⟩,⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p24_0_6_valid,leaf_Hlawka330_advB1Span2Cap64p24_0_7_valid⟩,leaf_Hlawka330_advB1Span2Cap64p24_0_8_valid⟩,⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p24_0_9_valid,leaf_Hlawka330_advB1Span2Cap64p24_0_10_valid⟩,leaf_Hlawka330_advB1Span2Cap64p24_0_11_valid⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p24_0_12_valid,leaf_Hlawka330_advB1Span2Cap64p24_0_13_valid⟩,leaf_Hlawka330_advB1Span2Cap64p24_0_14_valid⟩⟩⟩⟩,⟨leaf_Hlawka330_advB1Span2Cap64p24_0_15_valid,leaf_Hlawka330_advB1Span2Cap64p24_0_16_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p24_0 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p24_0.orders model_Hlawka330_advB1Span2Cap64p24_0.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p24_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p24_0.orders model_Hlawka330_advB1Span2Cap64p24_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p24_0.orders model_Hlawka330_advB1Span2Cap64p24_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p24_0.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p24_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p24_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p24_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p24_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p24_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p24_0_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p24_0_6_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p24_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p24_0.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p24_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p24_0.signs i (model_Hlawka330_advB1Span2Cap64p24_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p24_0 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p24_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p24_0 valid_Hlawka330_advB1Span2Cap64p24_0
private def cap_Hlawka330_advB1Span2Cap64p24_1_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p24_1_1_valid : cap_Hlawka330_advB1Span2Cap64p24_1_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p24_1_1) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p24_1_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p24_1_2_valid : cap_Hlawka330_advB1Span2Cap64p24_1_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p24_1_2) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p24_1 : ChartReplay 128 11 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 143275252630968217922474752709216604718313125079206762735764213126495656564504132448282351240519037066556914993288222281631557494065322693169169887631579882805111974519600329164222710568679068959085256881204867036240829334870028232739025472886737964327742848544878463386995406954529816 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p24_0_0,cap_Hlawka330_advB1Span2Cap64p24_1_1,cap_Hlawka330_advB1Span2Cap64p24_1_2,cap_Hlawka330_advB1Span2Cap64p24_0_2,cap_Hlawka330_advB1Span2Cap64p24_0_4,cap_Hlawka330_advB1Span2Cap64p24_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p24_1_0 : ReplayLeaf 11 6 := (decodeReplayLeaf 16 1180042604273554919094068891781653282478305977521943733826171545009368049019629284657348938201525323889114156033438316450947086464307392774057484989165986565150198378547119659559929447092740956046377809694123980260802457864913397631453556893548800 (-2152013472455205340779/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_1_1 : ReplayLeaf 11 6 := (decodeReplayLeaf 16 1377778508959311387721948869065092684903788904420166011759021453300283442621217297179399116394762492027943366925689285489510569197223877727876419834178184351039339712446994492206241063997751327248033653899127635478595010694502000570683024499323010 (-412831003144172463633/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_1_2 : ReplayLeaf 11 6 := (decodeReplayLeaf 16 1346516799590391738305896534537927900949476010476490924928858135333597317699675189905335612009638723483784669074968617681980179423497824020191859695222864475673606800024337730985611478672088889377285724227622532665494364751704840034660386779095168 (-132892992336628883421/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_1_3 : ReplayLeaf 11 6 := (decodeReplayLeaf 16 2472164111672687963636113887263569681426305572859592107594908161783858171004264882765517213418137200299322882433338467338937915156714694915412245831117604934842056273021704354552755036802572290772382327493362761758588433792948866772627028203868294 (-1075355048667784423779/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p24_1 : ChartTree 11 6 :=
  .split 1 true
    (.split 0 false
      (.split 0 true
        (.leaf leaf_Hlawka330_advB1Span2Cap64p24_1_0)
        (.leaf leaf_Hlawka330_advB1Span2Cap64p24_1_1))
      (.leaf leaf_Hlawka330_advB1Span2Cap64p24_1_2))
    (.leaf leaf_Hlawka330_advB1Span2Cap64p24_1_3)

private theorem support_Hlawka330_advB1Span2Cap64p24_1 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p24_1.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p24_1_0_valid : leaf_Hlawka330_advB1Span2Cap64p24_1_0.Valid model_Hlawka330_advB1Span2Cap64p24_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false) leaf_Hlawka330_advB1Span2Cap64p24_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_1_1_valid : leaf_Hlawka330_advB1Span2Cap64p24_1_1.Valid model_Hlawka330_advB1Span2Cap64p24_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p24_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_1_2_valid : leaf_Hlawka330_advB1Span2Cap64p24_1_2.Valid model_Hlawka330_advB1Span2Cap64p24_1 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p24_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_1_3_valid : leaf_Hlawka330_advB1Span2Cap64p24_1_3.Valid model_Hlawka330_advB1Span2Cap64p24_1 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_1) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p24_1_3 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p24_1 : tree_Hlawka330_advB1Span2Cap64p24_1.Valid model_Hlawka330_advB1Span2Cap64p24_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p24_1_0_valid,leaf_Hlawka330_advB1Span2Cap64p24_1_1_valid⟩,leaf_Hlawka330_advB1Span2Cap64p24_1_2_valid⟩,leaf_Hlawka330_advB1Span2Cap64p24_1_3_valid⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p24_1 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p24_1.orders model_Hlawka330_advB1Span2Cap64p24_1.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p24_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p24_1.orders model_Hlawka330_advB1Span2Cap64p24_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p24_1.orders model_Hlawka330_advB1Span2Cap64p24_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p24_1.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p24_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p24_1_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p24_1_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p24_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p24_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p24_0_6_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p24_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p24_1.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p24_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p24_1.signs i (model_Hlawka330_advB1Span2Cap64p24_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p24_1 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p24_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p24_1 valid_Hlawka330_advB1Span2Cap64p24_1
private def model_Hlawka330_advB1Span2Cap64p24_2 : ChartReplay 128 81 9 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 514919350046605062027810807259933190380526719327485464518420850973951838764214323370584171419490798328883426335676487158816514519460262920976639417870644487598498728405556552280877441879232693905000546880427196953203315628046014259860638433324910245420421683415026752687127962481391026944034478951742039767479557282403948762121747863454629142926807358435820508645983788379974274862702680400707326582050390202123380086610020590011696114438551907803831040649914801912316237928579186258627623839213054210178467967546479304535893165786764882631780460299064557254060583946649782688726566424086581258035402889588023250868410489121337656625692768566719665166617789636383491779523245845793858076106402589632173602576522978456111070831021594627994429191424569408275098328375442582128469623977682215623960747309480224615937209862254309802376907827467285097731672552754465607321068029009210702450016337059060775234766030506121467780048017242427744478512096799585443903969077807742992857723663958236872498905031883183315241745965071150117821179812705439247141177125297391952313492293862875823892242689311192663047484672280138953839667866877547574999800401525047981730375174693001917031345526516514293766089891027313003817521282477437823581635821810392983481179920573207854705922311131309379662018396356285488947581073461505585839094214689055417228780707407225417871053492551010757495080482301045945432619683628977915244482610637602755802352476627110915453597936417247752907425090526288612197819204449102334873589770746666710838467183800461443904844531445900972467698723296183239238773090573119711239598166044659790992797615452302858648251172553762513687819421173241223836514816241217220791600414192954879073210047327519929542260576810607820811088560743263342300709545766298150466050763645576557484060265805473574334607561514598075388769526267146306833181455656688356286046661113747007401159414317949656892439508514306006406618672571748760978108282465816368149663374197743416185369882560535350337295214301145274519310157021653701834578654270898833451381047432305456038051770824937799364398993061400162825672073 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p24_1_1,cap_Hlawka330_advB1Span2Cap64p24_0_0,cap_Hlawka330_advB1Span2Cap64p24_0_1,cap_Hlawka330_advB1Span2Cap64p24_0_6,cap_Hlawka330_advB1Span2Cap64p24_0_2,cap_Hlawka330_advB1Span2Cap64p24_0_3,cap_Hlawka330_advB1Span2Cap64p24_0_5,cap_Hlawka330_advB1Span2Cap64p24_1_2,cap_Hlawka330_advB1Span2Cap64p24_0_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p24_2_0 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 2878630903811530598467481910306971248550901602151260657119219513319123109909242146956157502923038624613734827275197766595120814810233678821108153711704623458124718926356039199350219652204586640649173308467109021639199364982083358330803242799587584 (-1075230524957444851887/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_2_1 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 3569019510466298405029170910477875900328298397631206327512158583526199691086754525901901187049995317866548162422473591563055822129363023010688498519935887225625522984328973133999152750626853987459764569950929175080425704565390468657117330399223938 (-1027669892341725009/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_2_2 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 2375024190898248968014534228818038874913657754180552513200361611118367394006065402683082456787438971510596686310926789440108848903777290563114518431836938480218233251201537400815121167007392288154776478734730519313861712031635676917875764435284101 (-1049238814113955239/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_2_3 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 3260397182548750643459108028203225711625701454378217948936912880386370789350770013581466649546036227410130591323030281614426491847500886763402860125602362716531047474571803205531936278554088199356851421080259037001241831539410367732628946741371015 (-1056029276317606893/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_2_4 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 3624419249753723983238958274818929362679344958648571504459068687707964480540644852710063128800042136490714005322012997222439977047426320281029524587145545830802633953716009904387862336045009613537519328561871619915073969788009234122134371323871750 (-1043621805702645231/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_2_5 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 2942326043757428355006887774464931912164024893440965753825217377742150233190359297805850722462095977132612389070596269000873611736803055339946309719720245798970003150420817672099301285348450116124786578312756675729761320164633281532757621399105799 (-2081491860715979509101/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_2_6 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 2548151632037874766866464919165288008385371806180658221412506831211789248536706239139441867108215498378186431499879589018164992357450722674413891347424005872902579705463785720981124697961575242817498900102660799586554795550696828955623561108897922 (-67239163580680497/15625000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_2_7 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 2173224391884965062149759615112960273297758743376722676504255686331705600115028938113089997529660136802438643136383377759359264358415323906740650531355556608025582081283583559380290333817426428916127013976120254086662025239059928067063385391321347 (-1059905793342444121227/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_2_8 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 2120844846384732512125565655709245428441931011657324528050437054751557717867882023316473787253387023671999636695873809637132804651138335587713916651796852400931751364568289073988831447294942766207391224541200172557120231243412415582383322909302914 (-524972962002723164433/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_2_9 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 2140767545116677533366404075015828892834512269890552836114665953400029484931792563462947117940024528547203083356948645734665124215710105834216429997307159836390634851413757415628077754865936793988305846226619989496327900926751189123077518151831682 (-1034424991004110377/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_2_10 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 2011835807825905015797596413713652961408885887440841656408863867292164487747396082284237533960819541900208453414706073338832821625452709629655637803125483396401951531685304845985343120706329307482143638071665797095939955228655901316130862711566465 (-65303253170287044543/15625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_2_11 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 2637329578922415234780260179259641194784357464577198268016153487475843450808923054386024750226641397648072956727626095148209282680664787344149163195433238085738954832936341674625832756502460131547206848820819273392994400883747620386293347630187013 (-1075620180436033161/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_2_12 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 2308423020865389602248537038315470294243250043793085908985016270537248318126612019065603480866320616046155931952179080263910668305124606635071720435378541576150873953822794539599204193594524614899524827543705257323982910857746790215626594295902341 (-2126251556086049147031/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_2_13 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 1433750134672082087616673128245521079482339121322346390548902713559608920426281454714519161821391942991108620768963398184717834261463528899970260103621930535706717150453131009388747974619972015622685483277937831315780810470863887039615470272196738 (-1071606255999829223379/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p24_2 : ChartTree 81 9 :=
  .split 2 false
    (.split 1 false
      (.split 1 true
        (.split 0 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p24_2_0)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p24_2_1))
        (.leaf leaf_Hlawka330_advB1Span2Cap64p24_2_2))
      (.split 1 true
        (.leaf leaf_Hlawka330_advB1Span2Cap64p24_2_3)
        (.split 2 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p24_2_4)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p24_2_5))))
    (.split 1 false
      (.split 2 true
        (.split 0 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p24_2_6)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p24_2_7))
        (.split 0 true
          (.split 1 true
            (.leaf leaf_Hlawka330_advB1Span2Cap64p24_2_8)
            (.leaf leaf_Hlawka330_advB1Span2Cap64p24_2_9))
          (.leaf leaf_Hlawka330_advB1Span2Cap64p24_2_10)))
      (.split 1 true
        (.leaf leaf_Hlawka330_advB1Span2Cap64p24_2_11)
        (.split 2 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p24_2_12)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p24_2_13))))

private theorem support_Hlawka330_advB1Span2Cap64p24_2 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p24_2.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p24_2_0_valid : leaf_Hlawka330_advB1Span2Cap64p24_2_0.Valid model_Hlawka330_advB1Span2Cap64p24_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 0 true false) leaf_Hlawka330_advB1Span2Cap64p24_2_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_2_1_valid : leaf_Hlawka330_advB1Span2Cap64p24_2_1.Valid model_Hlawka330_advB1Span2Cap64p24_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p24_2_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_2_2_valid : leaf_Hlawka330_advB1Span2Cap64p24_2_2.Valid model_Hlawka330_advB1Span2Cap64p24_2 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p24_2_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_2_3_valid : leaf_Hlawka330_advB1Span2Cap64p24_2_3.Valid model_Hlawka330_advB1Span2Cap64p24_2 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p24_2_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_2_4_valid : leaf_Hlawka330_advB1Span2Cap64p24_2_4.Valid model_Hlawka330_advB1Span2Cap64p24_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) leaf_Hlawka330_advB1Span2Cap64p24_2_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_2_5_valid : leaf_Hlawka330_advB1Span2Cap64p24_2_5.Valid model_Hlawka330_advB1Span2Cap64p24_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p24_2_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_2_6_valid : leaf_Hlawka330_advB1Span2Cap64p24_2_6.Valid model_Hlawka330_advB1Span2Cap64p24_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 true false) leaf_Hlawka330_advB1Span2Cap64p24_2_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_2_7_valid : leaf_Hlawka330_advB1Span2Cap64p24_2_7.Valid model_Hlawka330_advB1Span2Cap64p24_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p24_2_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_2_8_valid : leaf_Hlawka330_advB1Span2Cap64p24_2_8.Valid model_Hlawka330_advB1Span2Cap64p24_2 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 0 true false).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p24_2_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_2_9_valid : leaf_Hlawka330_advB1Span2Cap64p24_2_9.Valid model_Hlawka330_advB1Span2Cap64p24_2 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p24_2_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_2_10_valid : leaf_Hlawka330_advB1Span2Cap64p24_2_10.Valid model_Hlawka330_advB1Span2Cap64p24_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p24_2_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_2_11_valid : leaf_Hlawka330_advB1Span2Cap64p24_2_11.Valid model_Hlawka330_advB1Span2Cap64p24_2 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p24_2_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_2_12_valid : leaf_Hlawka330_advB1Span2Cap64p24_2_12.Valid model_Hlawka330_advB1Span2Cap64p24_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false) leaf_Hlawka330_advB1Span2Cap64p24_2_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_2_13_valid : leaf_Hlawka330_advB1Span2Cap64p24_2_13.Valid model_Hlawka330_advB1Span2Cap64p24_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p24_2_13 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p24_2 : tree_Hlawka330_advB1Span2Cap64p24_2.Valid model_Hlawka330_advB1Span2Cap64p24_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p24_2_0_valid,leaf_Hlawka330_advB1Span2Cap64p24_2_1_valid⟩,leaf_Hlawka330_advB1Span2Cap64p24_2_2_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p24_2_3_valid,⟨leaf_Hlawka330_advB1Span2Cap64p24_2_4_valid,leaf_Hlawka330_advB1Span2Cap64p24_2_5_valid⟩⟩⟩,⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p24_2_6_valid,leaf_Hlawka330_advB1Span2Cap64p24_2_7_valid⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p24_2_8_valid,leaf_Hlawka330_advB1Span2Cap64p24_2_9_valid⟩,leaf_Hlawka330_advB1Span2Cap64p24_2_10_valid⟩⟩,⟨leaf_Hlawka330_advB1Span2Cap64p24_2_11_valid,⟨leaf_Hlawka330_advB1Span2Cap64p24_2_12_valid,leaf_Hlawka330_advB1Span2Cap64p24_2_13_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p24_2 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p24_2.orders model_Hlawka330_advB1Span2Cap64p24_2.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p24_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p24_2.orders model_Hlawka330_advB1Span2Cap64p24_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p24_2.orders model_Hlawka330_advB1Span2Cap64p24_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p24_2.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p24_1_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p24_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p24_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p24_0_6_valid
    · exact cap_Hlawka330_advB1Span2Cap64p24_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p24_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p24_0_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p24_1_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p24_0_4_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p24_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p24_2.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p24_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p24_2.signs i (model_Hlawka330_advB1Span2Cap64p24_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p24_2 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p24_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p24_2 valid_Hlawka330_advB1Span2Cap64p24_2

private def model_Hlawka330_advB1Span2Cap64p24_3 : ChartReplay 128 7 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 6176190985992351608426315380258096725629947533776684190427132002566617124381909105283919757393877960682424231348590806791043287016775660584628620786555101578783495746867688850059320 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p24_3_0 : ReplayLeaf 7 0 := (decodeReplayLeaf 16 3659476830526286326496971894182785428503480536645437557346573012282107841514210754611921558643158277243248493393430306790806155023973451903832869368460533258484819912188961826241506594710481311871953395161655383102470742153713710498635795347177472 (-214906850521843941/50000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p24_3 : ChartTree 7 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p24_3_0

private theorem support_Hlawka330_advB1Span2Cap64p24_3 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p24_3.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p24_3_0_valid : leaf_Hlawka330_advB1Span2Cap64p24_3_0.Valid model_Hlawka330_advB1Span2Cap64p24_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_3) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p24_3_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p24_3 : tree_Hlawka330_advB1Span2Cap64p24_3.Valid model_Hlawka330_advB1Span2Cap64p24_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p24_3_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p24_3 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p24_3.orders model_Hlawka330_advB1Span2Cap64p24_3.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p24_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p24_3.orders model_Hlawka330_advB1Span2Cap64p24_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p24_3.orders model_Hlawka330_advB1Span2Cap64p24_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p24_3.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p24_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p24_3.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p24_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p24_3.signs i (model_Hlawka330_advB1Span2Cap64p24_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p24_3 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p24_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p24_3 valid_Hlawka330_advB1Span2Cap64p24_3
private def model_Hlawka330_advB1Span2Cap64p24_4 : ChartReplay 128 34 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 6065167174959467809414129119682364272923381417587282642245807578180027745896500802872518349108225562810831540806693867641962920446584671780408025029673660761225549366799028940855977799012052992992522506312318929654986862528782061081408801873900176399514730345047636595110975191039579677841752322185395092173249777868883473140965299215673725620647966619799651570011388934366057927089272715687732900608069483140336315132967876366096475873427525704673348986532495732559479594519221551856602034101634715078725041864187588318857428783337649450625230060074488667042009563979803187671059764202047885622381264741902353968375233643070980455478254326974359276307660337091549449136091221686576827804419384177456714495344442431707107333790677104895554639425431224245142098249003393011690141482565504785523122857325757870688103364674216662068571813743289633169750336329913350094690911434404681 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p24_0_0,cap_Hlawka330_advB1Span2Cap64p24_1_1,cap_Hlawka330_advB1Span2Cap64p24_0_3,cap_Hlawka330_advB1Span2Cap64p24_0_6,cap_Hlawka330_advB1Span2Cap64p24_0_2,cap_Hlawka330_advB1Span2Cap64p24_1_2,cap_Hlawka330_advB1Span2Cap64p24_0_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p24_4_0 : ReplayLeaf 34 7 := (decodeReplayLeaf 16 405148922317399754083808784240529775597274108889860985777009185503656207897282215872169594511875726689283417939379977586945610444582616706807982155488062550964716685405185644206989207747936474166389266947032892447040437334513529073496734506156288 (-104794901927578401729/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_4_1 : ReplayLeaf 34 7 := (decodeReplayLeaf 16 3320382119448309592620541587459386290577062198500156852609274696936149031605518703697277313548649139804525328045399701563380765055720212697253656907248093579732446473782118518305953028911119386001406797084818598822413933858837108519189981024202886 (-132465331454838437331/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_4_2 : ReplayLeaf 34 7 := (decodeReplayLeaf 16 1706980282936580277757553024278045911662807197541035003984304287629377232399772651375173308872114028151764086181915952102212721715269753089096454677399360593090261409753904613073701787232527430522340614640551915946443454294128386686881094353551616 (-33426338992444803/7812500000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_4_3 : ReplayLeaf 34 7 := (decodeReplayLeaf 16 1630502455135126410063957920448997236164197005064260996698155732216737088828418219548363035250883099991169638823637883366405849024686461187181624731049490069653191140217788576820954235382229083193326066782118810623878471546604292210317882332905601 (-2098295226002557654377/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_4_4 : ReplayLeaf 34 7 := (decodeReplayLeaf 16 2960114691354606914007156815285553958194864445214090482447222598456766887053848998859511837507042895475231616296179888561308765531842080705917831998228128563115724770683913527418100591153579066278375617727120354960734249959223934927033984539091078 (-2109408912960322629453/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_4_5 : ReplayLeaf 34 7 := (decodeReplayLeaf 16 2702301591538347183531501875944718761310102463696961892494008582114839992618217667275417181242771413581967917490264323082231706710380094657427743950494941034010552710479435249905710690103546058750864756030595043239624207834553669940681270394093826 (-2121164183500560176403/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_4_6 : ReplayLeaf 34 7 := (decodeReplayLeaf 16 1849325252197718715409858952035809019329196153735020141531011435812347087489114643149065320177941980615153242999197323466325399632996845767841265402796848635499199878104222844691837139307223224392141773983005681298178249022182581982527662138892550 (-1074910634138803257351/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p24_4 : ChartTree 34 7 :=
  .split 0 false
    (.split 1 true
      (.split 0 true
        (.split 2 true
          (.split 1 false
            (.leaf leaf_Hlawka330_advB1Span2Cap64p24_4_0)
            (.leaf leaf_Hlawka330_advB1Span2Cap64p24_4_1))
          (.leaf leaf_Hlawka330_advB1Span2Cap64p24_4_2))
        (.leaf leaf_Hlawka330_advB1Span2Cap64p24_4_3))
      (.leaf leaf_Hlawka330_advB1Span2Cap64p24_4_4))
    (.split 0 true
      (.leaf leaf_Hlawka330_advB1Span2Cap64p24_4_5)
      (.leaf leaf_Hlawka330_advB1Span2Cap64p24_4_6))

private theorem support_Hlawka330_advB1Span2Cap64p24_4 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p24_4.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p24_4_0_valid : leaf_Hlawka330_advB1Span2Cap64p24_4_0.Valid model_Hlawka330_advB1Span2Cap64p24_4 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_4) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p24_4_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_4_1_valid : leaf_Hlawka330_advB1Span2Cap64p24_4_1.Valid model_Hlawka330_advB1Span2Cap64p24_4 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_4) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p24_4_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_4_2_valid : leaf_Hlawka330_advB1Span2Cap64p24_4_2.Valid model_Hlawka330_advB1Span2Cap64p24_4 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p24_4_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_4_3_valid : leaf_Hlawka330_advB1Span2Cap64p24_4_3.Valid model_Hlawka330_advB1Span2Cap64p24_4 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p24_4_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_4_4_valid : leaf_Hlawka330_advB1Span2Cap64p24_4_4.Valid model_Hlawka330_advB1Span2Cap64p24_4 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_4) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p24_4_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_4_5_valid : leaf_Hlawka330_advB1Span2Cap64p24_4_5.Valid model_Hlawka330_advB1Span2Cap64p24_4 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_4) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB1Span2Cap64p24_4_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_4_6_valid : leaf_Hlawka330_advB1Span2Cap64p24_4_6.Valid model_Hlawka330_advB1Span2Cap64p24_4 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_4) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p24_4_6 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p24_4 : tree_Hlawka330_advB1Span2Cap64p24_4.Valid model_Hlawka330_advB1Span2Cap64p24_4 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p24_4_0_valid,leaf_Hlawka330_advB1Span2Cap64p24_4_1_valid⟩,leaf_Hlawka330_advB1Span2Cap64p24_4_2_valid⟩,leaf_Hlawka330_advB1Span2Cap64p24_4_3_valid⟩,leaf_Hlawka330_advB1Span2Cap64p24_4_4_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p24_4_5_valid,leaf_Hlawka330_advB1Span2Cap64p24_4_6_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p24_4 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p24_4.orders model_Hlawka330_advB1Span2Cap64p24_4.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p24_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p24_4.orders model_Hlawka330_advB1Span2Cap64p24_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p24_4.orders model_Hlawka330_advB1Span2Cap64p24_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p24_4.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p24_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p24_1_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p24_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p24_0_6_valid
    · exact cap_Hlawka330_advB1Span2Cap64p24_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p24_1_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p24_0_5_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p24_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p24_4.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p24_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p24_4.signs i (model_Hlawka330_advB1Span2Cap64p24_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p24_4 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p24_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p24_4 valid_Hlawka330_advB1Span2Cap64p24_4

private def model_Hlawka330_advB1Span2Cap64p24_5 : ChartReplay 128 6 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 83914508943337153551892103245282184688718811863033782247699100634918802303727419363833674913261162203784484297154761142789943981559030518346444885621963404 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p24_5_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 3532277839298533427798011739554778898948837424261806578625289927762840873559276143315840220585308548181262370500789031040527781189128553829443541558526555510279536371782342496031141059781764987459520279888227230860519772676422360175284903918186496 (-536896699891269771/125000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p24_5 : ChartTree 6 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p24_5_0

private theorem support_Hlawka330_advB1Span2Cap64p24_5 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p24_5.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p24_5_0_valid : leaf_Hlawka330_advB1Span2Cap64p24_5_0.Valid model_Hlawka330_advB1Span2Cap64p24_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_5) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p24_5_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p24_5 : tree_Hlawka330_advB1Span2Cap64p24_5.Valid model_Hlawka330_advB1Span2Cap64p24_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p24_5_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p24_5 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p24_5.orders model_Hlawka330_advB1Span2Cap64p24_5.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p24_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p24_5.orders model_Hlawka330_advB1Span2Cap64p24_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p24_5.orders model_Hlawka330_advB1Span2Cap64p24_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p24_5.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p24_5.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p24_5.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p24_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p24_5.signs i (model_Hlawka330_advB1Span2Cap64p24_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p24_5 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p24_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p24_5 valid_Hlawka330_advB1Span2Cap64p24_5
private def model_Hlawka330_advB1Span2Cap64p24_6 : ChartReplay 128 78 9 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 741447031113346801515912437903941364559306048446121005585416162964137394264657094004096095340577640354500676185345739879131018066649879553421494898807313020227991417108545782196531983008126459759849628314367316707054051999025609618858232591700252775247823918661089733107608799562812133426331741453497485601097064851132774635757347205563602696138319336352574026747151626604344961022822017731666759314549241496845382224490976212431490566641350714218439304642508781748085837909272472079211181132804021249483626991703357758110046214668127830164973811462301496058483357189222327694473315639296858009656949085087758194014352489997183661544091183093505460015985879659798502068698551089952937685027335319083626774103103349745844577177304214538572219616967411388936315950733130726526882881460901981926624658064197279586074451891349708124672253436525304145747692911707373513435996797429205169095190638332874863094953125707297413243291588220697296492660014028150375825932207503544647447586974315130438754913083495077276939932539212340711812266133959650921092201354659414020655917631418397300773209918752482896875308992639136283158185789970986879815894959069277708256360311485361776621300403055435155356229947487044452497885773135976631996469308502580899041000883748529361265639528093460191563105068015242358621176078266058576718683588462653262343649035329136243922075391543565845490407530067490779175546024797815048691359696121969739588084629878068554184614198517051229810451465070434908077268686281176100230496187471060453191783783817716085862397085463874973865972537214146114005907192671380602124816749576698337538616105208256784142870004782977783553583608387491849150997770510631015983376426078427637254786617231187019178169327457313480607261471449516467401045906912165921505416782367448524887692832071780010914253398267870612455241841765179489501857421807864150841746287724776585855973638400593333706081336829132743446364927005746831314011916531609297689762970405756326310326212634658639431239671029668574721099345323814536198 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p24_0_0,cap_Hlawka330_advB1Span2Cap64p24_0_1,cap_Hlawka330_advB1Span2Cap64p24_0_2,cap_Hlawka330_advB1Span2Cap64p24_1_2,cap_Hlawka330_advB1Span2Cap64p24_0_3,cap_Hlawka330_advB1Span2Cap64p24_1_1,cap_Hlawka330_advB1Span2Cap64p24_0_5,cap_Hlawka330_advB1Span2Cap64p24_0_6,cap_Hlawka330_advB1Span2Cap64p24_0_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p24_6_0 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 2258805491968526902937512068376004238807943032882936049971249395097031082167676842304830288629399189858249067068906594433147788572347758858005890186976144651635445050646570223052603947979423565211525698922306020091373225072025194403352001271824896 (-33574130675517237/7812500000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_6_1 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 2434604045921011130407776423590488383435712888262066813328037625962544476951123440564690204030114069224499209706752434425647637836373744060892254092390109457485926719271937065357857397335425790848209429317934632946040856927212894162378739698131077 (-524673220248156822423/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_6_2 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 2474539565767469484637640843537413831919681953979008274495093272776220809546475269210397170264945611830607776633931187331595444185850630804627118240259769816795788891607972452051613099660128492514241395980373462358869236148020210011303304238534915 (-2114974779675950335647/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_6_3 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 2493200368814923534626421843664753458671956469957491967967228631660368776891740531688989179099665465406560413569619407714723755860679465958067078674952934841935676133344072547698702970312519081771861559117100159405863037566270015337257811754786946 (-415710786260188252071/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_6_4 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 2049686088487000306491702585979791426075366977982049819531942200445065448849951235742295590457565580520825443689990435182371140951408651552788435939554455691425038087453496991734612736413703235815986920955278791398926260987324781807627827384295554 (-265869147673343367/62500000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_6_5 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 2410984219702279987259660182604747360814722649225314724783356539564690738633102597938716359268414920984048524464679079363516983379511504429076072250997834300546443356326992039094918878602020175882111969957268144302679774859492589193630449489830018 (-1042649125379886361227/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_6_6 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 2078525120674548758873411900842855498694800077990352178982912441311966333104730358668397754679769727166427149755030093998991911051412729095604971760432950231748790834609713690111246265720251464485985858885944268640605551428605582116119680356192385 (-1039275273165244034013/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_6_7 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 3290620270528954767461046621334316159144212500069358796109656856551612794454336915954524422462534321380175566370137767541612135794162626577867275173852810038124910574498351905079287554102374509647463979060751090295158632036844271250103620958945796 (-1057380407025470249961/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_6_8 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 3539271752936819648141222662925342200396898693392123134988971173626809040553152846468327999227465823595698969690612829786267534689207602984193312966850506208121968288169387438298797279647685861791639274994704185630842209149456979001096380204585219 (-2086051487360425662561/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_6_9 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 3110906758602566039402425139112798864279037201063813035579568838946242712697143913550666506014062848181986232652296980335346421149143556575981085902941924681120851589516593982594033123060932046715011972881502359560609309167699943006221368902025734 (-520732944044036619/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_6_10 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 2468855239745028048601889567411268416376463418209134587512593544183286738167291707522851845898123993776902539733602498184081918776493005208687918389445694985337711215733694772434119940439230429059666701106501185300211949296480208982870639538315394 (-1075396902603010051281/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_6_11 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 2515208775576996619449377195835967023603970150886743362112526176408547389758229600138697501845704366043181875501628961470298517458423431848864374591326272469621727784226472702925294872114897025900753894000745245512370660525544779577658271072927874 (-1075673044919383869657/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_6_12 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 3599389581280271826154818620355324364700403640867964938077800651864639454171495140391291922566363482812006280125838664590873190927802183128855240303862444270758300271487525050971816928513180642385528094670907710501723122871074188503297441046253696 (-129551837030603155947/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_6_13 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 3519861110828843631165486346966874307630365430861620296848274459667297493212272070349438995204049223492346462191546056885248453868226883279681491805364788501915776376735063787683523841190017262595281854961504340395317083387879866646730794653188226 (-2027030254685508883329/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_6_14 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 1240472058104018681803343248589633423113173442141997772021164160197721155793379885522665213982080794290610638321744392201072489417264540003270319023739622738709686818603026589462919383005475001558175358559705415348879670550971863645068811446657154 (-133452516570064011399/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_6_15 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 2270612201305333331415570667165407164258387090619818014399042394254577766068816673102011045059108161903312280004616995167340146952024339102280532444819679261979121965050777191022245956698166562364321481665846329859950450562736478476377322466144386 (-1072977614331027837/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_6_16 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 1848568771169694388080796274128947790653723998554459390143949606849662471417698807935856452203893228138222668767592657086519636811859719935401956941692029384304645008027243852422580715666086212754291048133931212284971022932843329767787729500856450 (-83032080526171270869/20000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p24_6 : ChartTree 78 9 :=
  .split 1 false
    (.split 2 false
      (.split 1 true
        (.leaf leaf_Hlawka330_advB1Span2Cap64p24_6_0)
        (.leaf leaf_Hlawka330_advB1Span2Cap64p24_6_1))
      (.split 2 true
        (.split 1 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p24_6_2)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p24_6_3))
        (.split 0 true
          (.split 1 true
            (.leaf leaf_Hlawka330_advB1Span2Cap64p24_6_4)
            (.leaf leaf_Hlawka330_advB1Span2Cap64p24_6_5))
          (.leaf leaf_Hlawka330_advB1Span2Cap64p24_6_6))))
    (.split 2 false
      (.split 1 true
        (.leaf leaf_Hlawka330_advB1Span2Cap64p24_6_7)
        (.split 2 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p24_6_8)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p24_6_9)))
      (.split 1 true
        (.leaf leaf_Hlawka330_advB1Span2Cap64p24_6_10)
        (.split 2 true
          (.split 0 true
            (.split 0 false
              (.leaf leaf_Hlawka330_advB1Span2Cap64p24_6_11)
              (.leaf leaf_Hlawka330_advB1Span2Cap64p24_6_12))
            (.leaf leaf_Hlawka330_advB1Span2Cap64p24_6_13))
          (.split 0 true
            (.split 0 false
              (.leaf leaf_Hlawka330_advB1Span2Cap64p24_6_14)
              (.leaf leaf_Hlawka330_advB1Span2Cap64p24_6_15))
            (.leaf leaf_Hlawka330_advB1Span2Cap64p24_6_16)))))

private theorem support_Hlawka330_advB1Span2Cap64p24_6 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p24_6.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p24_6_0_valid : leaf_Hlawka330_advB1Span2Cap64p24_6_0.Valid model_Hlawka330_advB1Span2Cap64p24_6 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_6) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p24_6_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_6_1_valid : leaf_Hlawka330_advB1Span2Cap64p24_6_1.Valid model_Hlawka330_advB1Span2Cap64p24_6 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_6) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p24_6_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_6_2_valid : leaf_Hlawka330_advB1Span2Cap64p24_6_2.Valid model_Hlawka330_advB1Span2Cap64p24_6 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p24_6_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_6_3_valid : leaf_Hlawka330_advB1Span2Cap64p24_6_3.Valid model_Hlawka330_advB1Span2Cap64p24_6 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p24_6_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_6_4_valid : leaf_Hlawka330_advB1Span2Cap64p24_6_4.Valid model_Hlawka330_advB1Span2Cap64p24_6 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_6) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p24_6_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_6_5_valid : leaf_Hlawka330_advB1Span2Cap64p24_6_5.Valid model_Hlawka330_advB1Span2Cap64p24_6 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_6) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p24_6_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_6_6_valid : leaf_Hlawka330_advB1Span2Cap64p24_6_6.Valid model_Hlawka330_advB1Span2Cap64p24_6 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p24_6_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_6_7_valid : leaf_Hlawka330_advB1Span2Cap64p24_6_7.Valid model_Hlawka330_advB1Span2Cap64p24_6 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_6) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p24_6_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_6_8_valid : leaf_Hlawka330_advB1Span2Cap64p24_6_8.Valid model_Hlawka330_advB1Span2Cap64p24_6 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) leaf_Hlawka330_advB1Span2Cap64p24_6_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_6_9_valid : leaf_Hlawka330_advB1Span2Cap64p24_6_9.Valid model_Hlawka330_advB1Span2Cap64p24_6 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p24_6_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_6_10_valid : leaf_Hlawka330_advB1Span2Cap64p24_6_10.Valid model_Hlawka330_advB1Span2Cap64p24_6 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_6) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p24_6_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_6_11_valid : leaf_Hlawka330_advB1Span2Cap64p24_6_11.Valid model_Hlawka330_advB1Span2Cap64p24_6 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p24_6_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_6_12_valid : leaf_Hlawka330_advB1Span2Cap64p24_6_12.Valid model_Hlawka330_advB1Span2Cap64p24_6 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p24_6_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_6_13_valid : leaf_Hlawka330_advB1Span2Cap64p24_6_13.Valid model_Hlawka330_advB1Span2Cap64p24_6 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_6) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p24_6_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_6_14_valid : leaf_Hlawka330_advB1Span2Cap64p24_6_14.Valid model_Hlawka330_advB1Span2Cap64p24_6 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p24_6_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_6_15_valid : leaf_Hlawka330_advB1Span2Cap64p24_6_15.Valid model_Hlawka330_advB1Span2Cap64p24_6 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p24_6_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_6_16_valid : leaf_Hlawka330_advB1Span2Cap64p24_6_16.Valid model_Hlawka330_advB1Span2Cap64p24_6 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_6) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p24_6_16 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p24_6 : tree_Hlawka330_advB1Span2Cap64p24_6.Valid model_Hlawka330_advB1Span2Cap64p24_6 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p24_6_0_valid,leaf_Hlawka330_advB1Span2Cap64p24_6_1_valid⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p24_6_2_valid,leaf_Hlawka330_advB1Span2Cap64p24_6_3_valid⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p24_6_4_valid,leaf_Hlawka330_advB1Span2Cap64p24_6_5_valid⟩,leaf_Hlawka330_advB1Span2Cap64p24_6_6_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p24_6_7_valid,⟨leaf_Hlawka330_advB1Span2Cap64p24_6_8_valid,leaf_Hlawka330_advB1Span2Cap64p24_6_9_valid⟩⟩,⟨leaf_Hlawka330_advB1Span2Cap64p24_6_10_valid,⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p24_6_11_valid,leaf_Hlawka330_advB1Span2Cap64p24_6_12_valid⟩,leaf_Hlawka330_advB1Span2Cap64p24_6_13_valid⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p24_6_14_valid,leaf_Hlawka330_advB1Span2Cap64p24_6_15_valid⟩,leaf_Hlawka330_advB1Span2Cap64p24_6_16_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p24_6 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p24_6.orders model_Hlawka330_advB1Span2Cap64p24_6.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p24_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p24_6.orders model_Hlawka330_advB1Span2Cap64p24_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p24_6.orders model_Hlawka330_advB1Span2Cap64p24_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p24_6.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p24_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p24_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p24_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p24_1_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p24_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p24_1_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p24_0_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p24_0_6_valid
    · exact cap_Hlawka330_advB1Span2Cap64p24_0_4_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p24_6.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p24_6.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p24_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p24_6.signs i (model_Hlawka330_advB1Span2Cap64p24_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p24_6 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p24_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p24_6 valid_Hlawka330_advB1Span2Cap64p24_6
private def model_Hlawka330_advB1Span2Cap64p24_7 : ChartReplay 128 12 4 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 28985526802537617916841657021725686207352543687843548077569298388855044733105812656786663222388390865537944110531393890177140409554654028382264378127781699639300540022654665027501366022227711159431447813126051386486771741815303371460747390662477832023410563582339777205971760900356505748295218605760526050035252 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p24_0_0,cap_Hlawka330_advB1Span2Cap64p24_1_2,cap_Hlawka330_advB1Span2Cap64p24_0_2,cap_Hlawka330_advB1Span2Cap64p24_0_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p24_7_0 : ReplayLeaf 12 4 := (decodeReplayLeaf 16 3601121363606830787686372393438583648432270875845913046225874578769207430969421047331823104300415724741439961447600507327013646003789707567081494729162455982709348797353486888487204105820161259810320572548157051770303938833323212732408455653847552 (-533273431057700727/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_7_1 : ReplayLeaf 12 4 := (decodeReplayLeaf 16 2236675550224641428173909836682825004281803350034814038501697063631488512552508875755293027477729742810095503304953802214721831215388033730705369401073749113670664088746731820724482797469075204012517167465843623161749488963616428058061331157577861 (-2048719720489710345747/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p24_7_2 : ReplayLeaf 12 4 := (decodeReplayLeaf 16 2724393192199243547190742916726811440553173246603647832325505377282600754003552989396556237239487442150661342986187911660847550034852699578163175725003682721659278883539403583498238672396833567906625607136720297108427951775081761036191040488841731 (-536956351540905378171/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p24_7 : ChartTree 12 4 :=
  .split 1 false
    (.split 1 true
      (.leaf leaf_Hlawka330_advB1Span2Cap64p24_7_0)
      (.leaf leaf_Hlawka330_advB1Span2Cap64p24_7_1))
    (.leaf leaf_Hlawka330_advB1Span2Cap64p24_7_2)

private theorem support_Hlawka330_advB1Span2Cap64p24_7 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p24_7.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p24_7_0_valid : leaf_Hlawka330_advB1Span2Cap64p24_7_0.Valid model_Hlawka330_advB1Span2Cap64p24_7 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_7) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p24_7_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_7_1_valid : leaf_Hlawka330_advB1Span2Cap64p24_7_1.Valid model_Hlawka330_advB1Span2Cap64p24_7 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_7) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p24_7_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p24_7_2_valid : leaf_Hlawka330_advB1Span2Cap64p24_7_2.Valid model_Hlawka330_advB1Span2Cap64p24_7 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p24_7) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p24_7_2 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p24_7 : tree_Hlawka330_advB1Span2Cap64p24_7.Valid model_Hlawka330_advB1Span2Cap64p24_7 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_Hlawka330_advB1Span2Cap64p24_7_0_valid,leaf_Hlawka330_advB1Span2Cap64p24_7_1_valid⟩,leaf_Hlawka330_advB1Span2Cap64p24_7_2_valid⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p24_7 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p24_7.orders model_Hlawka330_advB1Span2Cap64p24_7.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p24_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p24_7.orders model_Hlawka330_advB1Span2Cap64p24_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p24_7.orders model_Hlawka330_advB1Span2Cap64p24_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p24_7.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p24_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p24_1_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p24_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p24_0_4_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p24_7.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p24_7.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p24_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p24_7.signs i (model_Hlawka330_advB1Span2Cap64p24_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p24_7 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p24_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p24_7 valid_Hlawka330_advB1Span2Cap64p24_7
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (67/20 : ℝ)≤p) (hb : p≤(17/5 : ℝ))
    (i : Fin 8) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 8 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]]]
    let S : Fin 8 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,true],![true,false,false]],![![true,true,true],![true,false,true],![false,false,false]],![![true,true,true],![true,false,true],![true,false,true]],![![true,true,true],![true,false,true],![false,false,true]],![![true,true,true],![true,false,true],![true,false,false]],![![true,true,true],![true,false,true],![false,false,false]],![![true,true,true],![true,false,true],![true,false,true]],![![true,true,true],![true,false,true],![false,false,true]]]
    OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p24_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p24_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p24_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p24_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p24_4 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p24_5 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p24_6 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p24_7 p ha hb X h

#print axioms solution
