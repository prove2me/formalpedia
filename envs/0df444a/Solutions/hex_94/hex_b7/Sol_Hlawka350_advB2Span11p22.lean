-- Prove2me | solution 1 for Hlawka350.advB2Span11p22
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:38:30.41274+00:00
-- url     : https://prove2.me/submissions/b13ab341-5773-4515-8aaa-e0a841c8135f

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerB2Span11N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10215844689665, 10215844689668), (10432946153773, 10432946153776), (10651292501080, 10651292501083),
  (10870872129182, 10870872129185), (11091673713336, 11091673713339), (11313686195878, 11313686195881), (11536898776187, 11536898776190),
  (11761300901166, 11761300901169), (11986882256197, 11986882256200), (12213632756554, 12213632756557), (12441542539229, 12441542539232),
  (12670601955163, 12670601955166), (12900801561840, 12900801561843), (13132132116235, 13132132116238), (13364584568090, 13364584568093),
  (13598150053498, 13598150053501), (13832819888778, 13832819888781), (14068585564628, 14068585564631), (14305438740529, 14305438740532),
  (14543371239404, 14543371239407), (14782375042504, 14782375042507), (15022442284503, 15022442284506), (15263565248820, 15263565248823),
  (15505736363116, 15505736363119), (15748948194989, 15748948194992), (15993193447842, 15993193447845), (16238464956915, 16238464956918),
  (16484755685478, 16484755685481), (16732058721175, 16732058721178), (16980367272505, 16980367272508), (17229674665448, 17229674665451),
  (17479974340211, 17479974340214), (17731259848104, 17731259848107), (17983524848528, 17983524848531), (18236763106078, 18236763106081),
  (18490968487748, 18490968487751), (18746134960243, 18746134960246), (19002256587386, 19002256587389), (19259327527610, 19259327527613),
  (19517342031552, 19517342031555), (19776294439718, 19776294439721), (20036179180235, 20036179180238), (20296990766683, 20296990766686),
  (20558723795991, 20558723795994), (20821372946413, 20821372946416), (21084932975566, 21084932975569), (21349398718535, 21349398718538),
  (21614765086042, 21614765086045), (21881027062666, 21881027062669), (22148179705132, 22148179705135), (22416218140642, 22416218140645),
  (22685137565273, 22685137565276), (22954933242409, 22954933242412), (23225600501235, 23225600501238), (23497134735272, 23497134735275),
  (23769531400952, 23769531400955), (24042786016248, 24042786016251), (24316894159331, 24316894159334), (24591851467279, 24591851467282),
  (24867653634816, 24867653634819), (25144296413093, 25144296413096), (25421775608499, 25421775608502), (25700087081514, 25700087081517),
  (25979226745585, 25979226745588)
]

def supportGridAdverse375BLowerB2Span11N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerB2Span11N64[i.val]!⟩

theorem supportGridValidAdverse375BLowerB2Span11N64 : supportGridAdverse375BLowerB2Span11N64.Valid (73/53:ℚ) (73/53:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (18/5 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (265407583517/1250000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (722648454239/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (1515407583517/1250000000000 : ℝ) ^ (18/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1515407583517/1250000000000:ℚ)) (y:=(2:ℚ)) (p:=(18/5:ℚ)) ⟨1515407583517, 1250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6784278788307/5000000000000 : ℝ) ^ (18/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6784278788307/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(18/5:ℚ)) ⟨6784278788307, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (18/5 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(32779/25000:ℚ),(50721/25000:ℚ),(368499/500000:ℚ),(265407583517/1250000000000:ℚ),(722648454239/5000000000000:ℚ)⟩
private def cap_adv350B2Span11_68_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(4451299/100000000:ℚ),(4451299/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_68_0_valid : cap_adv350B2Span11_68_0.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_68_0) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_68_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8321869276509/10000000000000:ℚ),(19006957/50000000:ℚ),(1053171/25000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_68_1_valid : cap_adv350B2Span11_68_1.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_68_1) (p:=(18/5:ℚ)) (caps:=![⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_68_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(21232607/100000000:ℚ),(4451299/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_68_2_valid : cap_adv350B2Span11_68_2.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_68_2) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_68_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8321869276509/10000000000000:ℚ),(1053171/25000000:ℚ),(19006957/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_68_3_valid : cap_adv350B2Span11_68_3.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_68_3) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_68_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(4451299/100000000:ℚ),(21232607/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_68_4_valid : cap_adv350B2Span11_68_4.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_68_4) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_68_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8321869283953/10000000000000:ℚ),(10187681/50000000:ℚ),(19006957/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_68_5_valid : cap_adv350B2Span11_68_5.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_68_5) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_68_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6779395183953/10000000000000:ℚ),(913451/2500000:ℚ),(913451/2500000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_68_6_valid : cap_adv350B2Span11_68_6.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_68_6) (p:=(18/5:ℚ)) (caps:=![⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B2Span11_68 : ChartReplay 64 120 7 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 21649324949170254337125437395506361294447267419523176290835728220404130205616219971412583857833093013198531931240906388612508383394847541439617120476889688530652001816738680308983461938357012729752697165649825838836774200524677138989737735315943329353903382615276914839079127121963640881907255180439953833957719047160134546654444461075553875999564535258305705026173545464452540327516230153132914453115983629040062195973470125765508413949878336106843490539537404294721214498770346988090691865217623632852686191932219068974923115940877301647463454084730267157285433937594018005756911641683349489733714388127392525517659745683685213142978025889273451902060437555631136784207374976031920647966431374481534381862317311864504877865781081421728089993406468055521605618252110542499303692062747550016175054719973439239091999808189867271923101291309737995543984740273992184287484531484296961894248254731384044384370672615638254896423781924753762633620893882375913932360143297177416869272778824149702893364194214169573646809068286937628383397859760737915555908856595550446772268608168900999047787569360747747309081347691601270998449625115131322742334166048182414425824003559087175190275623542520668631770843274584571032762078036644575814729648702395677724956396091702771895473735188364714829525559845380165001952114920746553296754695885998770519754140145412434172517897721378592059584380374737350611370227479372176870936697037756500660191772309307964089628597898108625224146945796916456989664846643373140020001130299572421967204741735203839804132299774238558987092517824514612632864634520875070108898676424211365777830719788490950083381009658117127720011689493404647632326934395759434201332550633968059940013273169609879916082387774648369128381974971704858114389503041504624117718412743338345567620518807588718817232531354727644148836259347749469408231303564879287134315893300468984086869974527399834428226854396242064169434087019665548496563279561230364919863404186183539871696078040500847753053069625533404607400515936048075690135182146789245027176341924374615793863451888837782168802325899671841003559172222453859931938152684437463600313948253356227203732688573097735919708354375271100614652880371149249653689217108315693984691872346390020568476182201498107405990467713172281050220787990213853770165986665601767323696200509158269980616954752240811377346318070083179000469430410550213594696456608977324716773003013519548983914863072338800805306550991529115219715035764930692686900812555025471841171678720997648597960171736542159856342847086927276014949266788975401500133907097064558280626967435719656941215226459602183617128441706906257548369453965944607281480007492681840751123736686245128886851828600837109742007458828168472838678243107732273994018633696888780845155391027854859383201864088110357660216323572212001921756823013106050857405233816553765189674567911522497199986645639141365930953116745567699723009196018976215746892168351941152230208890465324818037197187978845701556127070982106644522750019771075158046444838677204599118150321339419615904257099431664260005683141980428958551857353163561588850115043820 j.val
  caps := ![cap_adv350B2Span11_68_0,cap_adv350B2Span11_68_1,cap_adv350B2Span11_68_2,cap_adv350B2Span11_68_3,cap_adv350B2Span11_68_4,cap_adv350B2Span11_68_5,cap_adv350B2Span11_68_6]
  extra := asRow 0 0

private def leaf_adv350B2Span11_68_0 : ReplayLeaf 120 7 := (decodeReplayLeaf 16 4222310670917603046861990722479235216942349540437824489034837081540987049969703210003942855055930765958054310581388884209976463482382513656494779300245955167554393443335463192449808125995408417783779503497533417698889729643297175829781110467723520 (-1215779708743137543/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_68_1 : ReplayLeaf 120 7 := (decodeReplayLeaf 16 4080980750572282406460392160628080267814620036306417502925129589880145120353461294021481635138505771089567760052195740516726380733282607730616301134241322239003884063082096011274161802780277794882481480629927779625986403365186927880186175961301248 (-1175084920107218193/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_68_2 : ReplayLeaf 120 7 := (decodeReplayLeaf 16 4165881478761307388744796146301279810428977596690324750783107112594261586931066406174874281499873414567700099817504753133058772550230373029619864502540436314598933519089691193763104151712727250089781664327427802905861680530989827198079353665487104 (-74970711460992807771/15625000000000000000:ℚ) true)
private def leaf_adv350B2Span11_68_3 : ReplayLeaf 120 7 := (decodeReplayLeaf 16 4107873503953371100421228205898850980594116009353947695709224303551597740844776610936636001071786000716289434614285014987615245728404850010490873374289507555589932785976124274426212829821747804315266896569486772988167495662586974447263349608386690 (-147853559856038127/31250000000000000:ℚ) true)
private def leaf_adv350B2Span11_68_4 : ReplayLeaf 120 7 := (decodeReplayLeaf 16 3611376873992324812042619996513016220145556246518668661410214872936379662195324023925860289633559018086073753534008757194609682256998205794034807571720694455116194281078672287026496618197768623420737600352260981819032022859834286800863996189032577 (-18539919151783099827/3906250000000000000:ℚ) true)
private def leaf_adv350B2Span11_68_5 : ReplayLeaf 120 7 := (decodeReplayLeaf 16 4083439971598377645511210481220369772541641817401858004165547613300722103183525049211554991283436778399854383997667945082145888104236274048603558627670030009547325077571133306910840421330132188648391054045596552434750462782200252793597849252225153 (-604011935197868326197/125000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_68_6 : ReplayLeaf 120 7 := (decodeReplayLeaf 16 3350706503944645592735325816409066661700473654094695228662757015058765784529831622135179145110590270283698093350965174197584997987906123597522720396965580050262090028829271555315270984434156887427945271601385795212196522894141434586645152501866625 (-604559169167663917101/125000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_68_7 : ReplayLeaf 120 7 := (decodeReplayLeaf 16 4117382144628520569608231761594989676521812383735978224794432799330661261193129228094890379847812652408843281555314683671677755664841593592756631671701578212313575090590246743598654377342169494173284394993572406198189600569995251974235814635634945 (-296391598772870229/62500000000000000:ℚ) true)
private def leaf_adv350B2Span11_68_8 : ReplayLeaf 120 7 := (decodeReplayLeaf 16 3281913041838456795719018076265369147850132978318208335281482047944112212167401961104178996756264923045826975786289361462381923107482989361697044588999561923506853943527509306497576947032997023826665625661155195617536063619425852715501497157607555 (-298214673251877556083/62500000000000000000:ℚ) true)
private def leaf_adv350B2Span11_68_9 : ReplayLeaf 120 7 := (decodeReplayLeaf 16 4178154063512748655440055443806626823945238342739641585040566824117195455413248176967014826246845658880495074860600528070147522430064597074426337537820878043135445988869150473623985360669266253025046623320967914070795084077285247513353358570377347 (-1205067988238967230517/250000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_68_10 : ReplayLeaf 120 7 := (decodeReplayLeaf 16 2563252053988277981343445194114762959270453569742812033959338811196037668310323323793777823237214690218945940844494074230249017345877885691473432792660834966746703133712894394254092692152392706213988263335221059780716398146136980143036122521272582 (-9502855558457949/1953125000000000:ℚ) true)
private def leaf_adv350B2Span11_68_11 : ReplayLeaf 120 7 := (decodeReplayLeaf 16 2750627921952918519211770031453464925209815595774821314842712694221760431921833682652689884365955685971472496729808672281973323883243949464393821743210680250709782943471223977569790798952242624765016960115372281472497707261565389787655494984335622 (-2416395430679547676257/500000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_68_12 : ReplayLeaf 120 7 := (decodeReplayLeaf 16 2671127061248751734356610860449140667777684636380242789663549817184759005570359350885526939328724330801357170956208019214672408747261336763003863252179569757033922694114226941826842047931965043548058609479653769505315943320199946234249636269170950 (-482582849969574782733/100000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_68_13 : ReplayLeaf 120 7 := (decodeReplayLeaf 16 1817097305862384240274516461882762864148951529138562948578656575351449958533655102012919043981878910430706777706360663094024385844043223057446060000318646516086628982457626328252986606813698233121619926572507771176059160619450296373985277752701190 (-2424505721410003784313/500000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_68_14 : ReplayLeaf 120 7 := (decodeReplayLeaf 16 4035060166833686677425620037508180710693043931028670802879365476236900688900104867489428489642655625025311654370807862712962106370928324451876244100203094412842888255438865639537879798952648186078546334667609853286573882406125756323129232191258884 (-1161862463857460031/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_68_15 : ReplayLeaf 120 7 := (decodeReplayLeaf 16 3849711140834258762945904344040538575292122880530134148346429910674255424898663057302611534334199216949947051473117850014869792284157332000037313122393934942841111496432805496821917938975301762289755141315999358793250514521483192797858919136714881 (-1206601706722330311/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_68_16 : ReplayLeaf 120 7 := (decodeReplayLeaf 16 3553394347036345763644969569441044550698691912398440036223853811741990908616792190498128777876495965730588815005331814118083096218065264960773854635985306390898627840179674322115520021596023683335580713982664852967932466431289617406178229280133251 (-1190308516838451830541/250000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_68_17 : ReplayLeaf 120 7 := (decodeReplayLeaf 16 2880531444206489290795082502344689241296914117222929520447907406675634830421753748911004328614521269076735242845421389312208498345094187210102200565189394013694259399830192385641459835892334700643171516713782417747213681668532190969109246564499718 (-59061494490591105357/12500000000000000000:ℚ) true)
private def leaf_adv350B2Span11_68_18 : ReplayLeaf 120 7 := (decodeReplayLeaf 16 1809905149029375926363610731004177002391508328830255252702806791747163637683972640308715077981193026121459314756968464578006683253952342227140894408269528653729277706970522423087776404686563582841608954652450668363136920016503053187899283635831046 (-299967368759488925583/62500000000000000000:ℚ) true)

private def tree_adv350B2Span11_68 : ChartTree 120 7 :=
  .split 2 true
    (.split 0 false
      (.split 1 true
        (.split 0 true
          (.split 2 false
            (.split 1 false
              (.leaf leaf_adv350B2Span11_68_0)
              (.leaf leaf_adv350B2Span11_68_1))
            (.leaf leaf_adv350B2Span11_68_2))
          (.split 2 false
            (.leaf leaf_adv350B2Span11_68_3)
            (.leaf leaf_adv350B2Span11_68_4)))
        (.split 2 false
          (.leaf leaf_adv350B2Span11_68_5)
          (.leaf leaf_adv350B2Span11_68_6)))
      (.split 0 true
        (.split 1 true
          (.split 2 false
            (.leaf leaf_adv350B2Span11_68_7)
            (.leaf leaf_adv350B2Span11_68_8))
          (.leaf leaf_adv350B2Span11_68_9))
        (.split 2 false
          (.leaf leaf_adv350B2Span11_68_10)
          (.split 1 true
            (.split 1 false
              (.leaf leaf_adv350B2Span11_68_11)
              (.leaf leaf_adv350B2Span11_68_12))
            (.leaf leaf_adv350B2Span11_68_13)))))
    (.split 0 false
      (.split 2 false
        (.leaf leaf_adv350B2Span11_68_14)
        (.leaf leaf_adv350B2Span11_68_15))
      (.split 0 true
        (.leaf leaf_adv350B2Span11_68_16)
        (.split 2 false
          (.leaf leaf_adv350B2Span11_68_17)
          (.leaf leaf_adv350B2Span11_68_18))))

private theorem support_adv350B2Span11_68 : ∀ j, ((model_adv350B2Span11_68.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_68_0_valid : leaf_adv350B2Span11_68_0.Valid model_adv350B2Span11_68 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_68) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false) leaf_adv350B2Span11_68_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_68_1_valid : leaf_adv350B2Span11_68_1.Valid model_adv350B2Span11_68 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_68) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B2Span11_68_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_68_2_valid : leaf_adv350B2Span11_68_2.Valid model_adv350B2Span11_68 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_68) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false true) leaf_adv350B2Span11_68_2 (by decide +kernel)
private theorem leaf_adv350B2Span11_68_3_valid : leaf_adv350B2Span11_68_3.Valid model_adv350B2Span11_68 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_68) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true true).bisect 2 false false) leaf_adv350B2Span11_68_3 (by decide +kernel)
private theorem leaf_adv350B2Span11_68_4_valid : leaf_adv350B2Span11_68_4.Valid model_adv350B2Span11_68 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_68) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true true).bisect 2 false true) leaf_adv350B2Span11_68_4 (by decide +kernel)
private theorem leaf_adv350B2Span11_68_5_valid : leaf_adv350B2Span11_68_5.Valid model_adv350B2Span11_68 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_68) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 false false) leaf_adv350B2Span11_68_5 (by decide +kernel)
private theorem leaf_adv350B2Span11_68_6_valid : leaf_adv350B2Span11_68_6.Valid model_adv350B2Span11_68 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_68) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 false true) leaf_adv350B2Span11_68_6 (by decide +kernel)
private theorem leaf_adv350B2Span11_68_7_valid : leaf_adv350B2Span11_68_7.Valid model_adv350B2Span11_68 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_68) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false) leaf_adv350B2Span11_68_7 (by decide +kernel)
private theorem leaf_adv350B2Span11_68_8_valid : leaf_adv350B2Span11_68_8.Valid model_adv350B2Span11_68 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_68) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 false true) leaf_adv350B2Span11_68_8 (by decide +kernel)
private theorem leaf_adv350B2Span11_68_9_valid : leaf_adv350B2Span11_68_9.Valid model_adv350B2Span11_68 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_68) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 true true) leaf_adv350B2Span11_68_9 (by decide +kernel)
private theorem leaf_adv350B2Span11_68_10_valid : leaf_adv350B2Span11_68_10.Valid model_adv350B2Span11_68 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_68) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false false) leaf_adv350B2Span11_68_10 (by decide +kernel)
private theorem leaf_adv350B2Span11_68_11_valid : leaf_adv350B2Span11_68_11.Valid model_adv350B2Span11_68 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_68) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 1 true false).bisect 1 false false) leaf_adv350B2Span11_68_11 (by decide +kernel)
private theorem leaf_adv350B2Span11_68_12_valid : leaf_adv350B2Span11_68_12.Valid model_adv350B2Span11_68 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_68) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 1 true false).bisect 1 false true) leaf_adv350B2Span11_68_12 (by decide +kernel)
private theorem leaf_adv350B2Span11_68_13_valid : leaf_adv350B2Span11_68_13.Valid model_adv350B2Span11_68 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_68) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 1 true true) leaf_adv350B2Span11_68_13 (by decide +kernel)
private theorem leaf_adv350B2Span11_68_14_valid : leaf_adv350B2Span11_68_14.Valid model_adv350B2Span11_68 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_68) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 2 false false) leaf_adv350B2Span11_68_14 (by decide +kernel)
private theorem leaf_adv350B2Span11_68_15_valid : leaf_adv350B2Span11_68_15.Valid model_adv350B2Span11_68 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_68) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 2 false true) leaf_adv350B2Span11_68_15 (by decide +kernel)
private theorem leaf_adv350B2Span11_68_16_valid : leaf_adv350B2Span11_68_16.Valid model_adv350B2Span11_68 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_68) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true false) leaf_adv350B2Span11_68_16 (by decide +kernel)
private theorem leaf_adv350B2Span11_68_17_valid : leaf_adv350B2Span11_68_17.Valid model_adv350B2Span11_68 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_68) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false false) leaf_adv350B2Span11_68_17 (by decide +kernel)
private theorem leaf_adv350B2Span11_68_18_valid : leaf_adv350B2Span11_68_18.Valid model_adv350B2Span11_68 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_68) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false true) leaf_adv350B2Span11_68_18 (by decide +kernel)

private theorem valid_adv350B2Span11_68 : tree_adv350B2Span11_68.Valid model_adv350B2Span11_68 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv350B2Span11_68_0_valid,leaf_adv350B2Span11_68_1_valid⟩,leaf_adv350B2Span11_68_2_valid⟩,⟨leaf_adv350B2Span11_68_3_valid,leaf_adv350B2Span11_68_4_valid⟩⟩,⟨leaf_adv350B2Span11_68_5_valid,leaf_adv350B2Span11_68_6_valid⟩⟩,⟨⟨⟨leaf_adv350B2Span11_68_7_valid,leaf_adv350B2Span11_68_8_valid⟩,leaf_adv350B2Span11_68_9_valid⟩,⟨leaf_adv350B2Span11_68_10_valid,⟨⟨leaf_adv350B2Span11_68_11_valid,leaf_adv350B2Span11_68_12_valid⟩,leaf_adv350B2Span11_68_13_valid⟩⟩⟩⟩,⟨⟨leaf_adv350B2Span11_68_14_valid,leaf_adv350B2Span11_68_15_valid⟩,⟨leaf_adv350B2Span11_68_16_valid,⟨leaf_adv350B2Span11_68_17_valid,leaf_adv350B2Span11_68_18_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B2Span11_68 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_68.orders model_adv350B2Span11_68.signs := by
    simpa only [model_adv350B2Span11_68,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_68.orders model_adv350B2Span11_68.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_68.orders model_adv350B2Span11_68.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_68.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_68_0_valid
    · exact cap_adv350B2Span11_68_1_valid
    · exact cap_adv350B2Span11_68_2_valid
    · exact cap_adv350B2Span11_68_3_valid
    · exact cap_adv350B2Span11_68_4_valid
    · exact cap_adv350B2Span11_68_5_valid
    · exact cap_adv350B2Span11_68_6_valid
  have hExtra : model_adv350B2Span11_68.extra.eval (chartPoint p X)≤model_adv350B2Span11_68.extra.bound := by
    simp only [model_adv350B2Span11_68,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_68.signs i (model_adv350B2Span11_68.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_68 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_68,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_68 valid_adv350B2Span11_68
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (18/5 : ℝ)≤p) (hb : p≤(73/20 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,true],![true,true,true]]]
    OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B2Span11_68 p ha hb X h

#print axioms solution
