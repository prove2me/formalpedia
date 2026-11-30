-- Prove2me | solution 1 for Hlawka330.advB1Span2Cap64p25
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:05:51.35092+00:00
-- url     : https://prove2.me/submissions/7df9d4f4-0fa7-4f1e-80b1-c6b806e1b788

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
private def cap_Hlawka330_advB1Span2Cap64p25_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(354013/6250000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p25_0_0_valid : cap_Hlawka330_advB1Span2Cap64p25_0_0.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p25_0_0) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p25_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(354013/6250000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p25_0_1_valid : cap_Hlawka330_advB1Span2Cap64p25_0_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p25_0_1) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p25_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(83119/1562500:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p25_0_2_valid : cap_Hlawka330_advB1Span2Cap64p25_0_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p25_0_2) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p25_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p25_0_3_valid : cap_Hlawka330_advB1Span2Cap64p25_0_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p25_0_3) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p25_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(40310071/100000000:ℚ),(10962581/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p25_0_4_valid : cap_Hlawka330_advB1Span2Cap64p25_0_4.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p25_0_4) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p25_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(40310071/100000000:ℚ),(83119/1562500:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p25_0_5_valid : cap_Hlawka330_advB1Span2Cap64p25_0_5.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p25_0_5) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p25_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3348060216633/5000000000000:ℚ),(9632677/25000000:ℚ),(9632677/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p25_0_6_valid : cap_Hlawka330_advB1Span2Cap64p25_0_6.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p25_0_6) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p25_0 : ChartReplay 128 37 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 4015143386886764047339617328232728679314620389101056926490605874406770386573038117491365153736428205075985246607868228563674193170247761118828505428611071563047431862303858843238642606483658237725297592820785106326182123795923148007438090281208752075392907198235726466000638408262950985827533613884520237087745391478304850930688465479646676507975926125510102761634147520354956117064947784059539344576359614076783775374725306501075569446250964686770597067448902250791866894232764866638884442083948316756912499714283244392991426468814268134966914205262031976314551886141114355152567979566449815399533739198620353355217897103378866932719660019413860443098509408670790612332225713577998195730880245559404024137013976750365559684581777081892936283065581692688961671447947416268303537296479577402780045092153512643350619245857126052562071998322040028730411140384887304169394433419924686097018163325931032881328184002563878063643267452461692676381238334649972929455 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p25_0_0,cap_Hlawka330_advB1Span2Cap64p25_0_1,cap_Hlawka330_advB1Span2Cap64p25_0_2,cap_Hlawka330_advB1Span2Cap64p25_0_3,cap_Hlawka330_advB1Span2Cap64p25_0_4,cap_Hlawka330_advB1Span2Cap64p25_0_5,cap_Hlawka330_advB1Span2Cap64p25_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p25_0_0 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 2119268538191572880836838883947649119556361367618266763606472194187700424869291455279988569810485408416153323360980917627995279844159089990683808208492573304143266109973387080734299972226214238165310011689820537199641233215505930393201405042622720 (-1073082282492610635717/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p25_0_1 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 1614192648113890477147873051315789747576993760294325669904147882390142435428532492319751504835216237475779469412975111791067928416782339935096366671999001519279790311230445885925871048603522017165830606831061051645322302981902537899627031248244865 (-1013565480422995401/244140625000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p25_0_2 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 1778401359480225628244487861986553428309348073666609141071761055621108325411440993779274875173057785551031309473520271717232087356892895850527311054648537261322227870480253783773870499529319715377848680146574066255516358374451415500672566410346752 (-53779583331412609953/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p25_0_3 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 1987048427908135377646210579070051804418457687337925300491450328277932599109659308711525977304148536687317257056808155621607378351151674275027123561783607554807561075879966247942163206810725916774560611110593728831059290165097688506624862417023105 (-2101525503800624447931/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p25_0_4 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 2087952677252316934703102515600333332720283348199106725733464529806458831519827772769084923458518525759365653935211057858911027599464054337467916305135208081268630819641625217697197335041107830997681517393008077749242242637394062673910508695322885 (-525909134207257795107/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p25_0_5 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 2021329106858472569581356741673246224513692402965412406284211544487671688912105016783381880251897471488837496518637775587816800241139202385725752011898747281126745323163442074899225663454916354181081887188037395415623491418241203168787595647688966 (-2150051184096011865099/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p25_0 : ChartTree 37 7 :=
  .split 0 false
    (.split 2 false
      (.split 0 true
        (.leaf leaf_Hlawka330_advB1Span2Cap64p25_0_0)
        (.leaf leaf_Hlawka330_advB1Span2Cap64p25_0_1))
      (.split 0 true
        (.leaf leaf_Hlawka330_advB1Span2Cap64p25_0_2)
        (.leaf leaf_Hlawka330_advB1Span2Cap64p25_0_3)))
    (.split 0 true
      (.leaf leaf_Hlawka330_advB1Span2Cap64p25_0_4)
      (.leaf leaf_Hlawka330_advB1Span2Cap64p25_0_5))

private theorem support_Hlawka330_advB1Span2Cap64p25_0 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p25_0.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p25_0_0_valid : leaf_Hlawka330_advB1Span2Cap64p25_0_0.Valid model_Hlawka330_advB1Span2Cap64p25_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p25_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 0 true false) leaf_Hlawka330_advB1Span2Cap64p25_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p25_0_1_valid : leaf_Hlawka330_advB1Span2Cap64p25_0_1.Valid model_Hlawka330_advB1Span2Cap64p25_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p25_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p25_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p25_0_2_valid : leaf_Hlawka330_advB1Span2Cap64p25_0_2.Valid model_Hlawka330_advB1Span2Cap64p25_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p25_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 0 true false) leaf_Hlawka330_advB1Span2Cap64p25_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p25_0_3_valid : leaf_Hlawka330_advB1Span2Cap64p25_0_3.Valid model_Hlawka330_advB1Span2Cap64p25_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p25_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p25_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p25_0_4_valid : leaf_Hlawka330_advB1Span2Cap64p25_0_4.Valid model_Hlawka330_advB1Span2Cap64p25_0 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p25_0) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB1Span2Cap64p25_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p25_0_5_valid : leaf_Hlawka330_advB1Span2Cap64p25_0_5.Valid model_Hlawka330_advB1Span2Cap64p25_0 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p25_0) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p25_0_5 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p25_0 : tree_Hlawka330_advB1Span2Cap64p25_0.Valid model_Hlawka330_advB1Span2Cap64p25_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p25_0_0_valid,leaf_Hlawka330_advB1Span2Cap64p25_0_1_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p25_0_2_valid,leaf_Hlawka330_advB1Span2Cap64p25_0_3_valid⟩⟩,⟨leaf_Hlawka330_advB1Span2Cap64p25_0_4_valid,leaf_Hlawka330_advB1Span2Cap64p25_0_5_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p25_0 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p25_0.orders model_Hlawka330_advB1Span2Cap64p25_0.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p25_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p25_0.orders model_Hlawka330_advB1Span2Cap64p25_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p25_0.orders model_Hlawka330_advB1Span2Cap64p25_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p25_0.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p25_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p25_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p25_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p25_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p25_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p25_0_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p25_0_6_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p25_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p25_0.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p25_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p25_0.signs i (model_Hlawka330_advB1Span2Cap64p25_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p25_0 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p25_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p25_0 valid_Hlawka330_advB1Span2Cap64p25_0
private def model_Hlawka330_advB1Span2Cap64p25_1 : ChartReplay 128 14 4 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 147808199240227502695345690609685109974957692182594110453584041316995444627955855317121126204432952258058057022724216161061642862510373363487653763017040844226203479009913296072044041264888762102508125183463408586789159855031260291053770266563057165936086169987123348477143443794064455930748477265038489076173471830688578999289311971259963247487466323558806781759 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p25_0_0,cap_Hlawka330_advB1Span2Cap64p25_0_3,cap_Hlawka330_advB1Span2Cap64p25_0_2,cap_Hlawka330_advB1Span2Cap64p25_0_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p25_1_0 : ReplayLeaf 14 4 := (decodeReplayLeaf 16 2575983585670606843524406300703268452268236517736217836416082830833398420070747128096094405811817385392337730334910721628021507270569487715620761598583507997454418070776206074223962377963239768780735151511226740736043684097545687267720690015871104 (-2129521949226537702933/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p25_1_1 : ReplayLeaf 14 4 := (decodeReplayLeaf 16 2382206189428019137749287774253438702309143616212987348065062363639395908723028997680754805479488431856036706104490488157281334924804017868223161995015148547265666306394790116528598648465305812938929613013796980801517854707373345873961769677222017 (-2036793803520121335963/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p25_1_2 : ReplayLeaf 14 4 := (decodeReplayLeaf 16 2618058886976735753229618746903323165476491936003180246021165868184303703526625478156269453805255308123198149077684165095596535693189054927305327769533617233316496518324029940912864220657750895239194915131312276349773973323802140933866643614781699 (-1066142825446834104159/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p25_1 : ChartTree 14 4 :=
  .split 0 false
    (.split 0 true
      (.leaf leaf_Hlawka330_advB1Span2Cap64p25_1_0)
      (.leaf leaf_Hlawka330_advB1Span2Cap64p25_1_1))
    (.leaf leaf_Hlawka330_advB1Span2Cap64p25_1_2)

private theorem support_Hlawka330_advB1Span2Cap64p25_1 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p25_1.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p25_1_0_valid : leaf_Hlawka330_advB1Span2Cap64p25_1_0.Valid model_Hlawka330_advB1Span2Cap64p25_1 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p25_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 0 true false) leaf_Hlawka330_advB1Span2Cap64p25_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p25_1_1_valid : leaf_Hlawka330_advB1Span2Cap64p25_1_1.Valid model_Hlawka330_advB1Span2Cap64p25_1 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p25_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p25_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p25_1_2_valid : leaf_Hlawka330_advB1Span2Cap64p25_1_2.Valid model_Hlawka330_advB1Span2Cap64p25_1 ((tailRatioRanges (1:ℚ)).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p25_1) (R:=(tailRatioRanges (1:ℚ)).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p25_1_2 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p25_1 : tree_Hlawka330_advB1Span2Cap64p25_1.Valid model_Hlawka330_advB1Span2Cap64p25_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_Hlawka330_advB1Span2Cap64p25_1_0_valid,leaf_Hlawka330_advB1Span2Cap64p25_1_1_valid⟩,leaf_Hlawka330_advB1Span2Cap64p25_1_2_valid⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p25_1 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p25_1.orders model_Hlawka330_advB1Span2Cap64p25_1.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p25_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p25_1.orders model_Hlawka330_advB1Span2Cap64p25_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p25_1.orders model_Hlawka330_advB1Span2Cap64p25_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p25_1.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p25_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p25_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p25_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p25_0_4_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p25_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p25_1.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p25_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p25_1.signs i (model_Hlawka330_advB1Span2Cap64p25_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p25_1 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p25_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p25_1 valid_Hlawka330_advB1Span2Cap64p25_1

private def model_Hlawka330_advB1Span2Cap64p25_2 : ChartReplay 128 8 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![true,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 399409637955644514346828221030095711116863086583660981882119973096233926919036979489822118999494524498551597497596260615615418575584309011009100004983556477261420453964302991483891448951922028851856546343687 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p25_2_0 : ReplayLeaf 8 0 := (decodeReplayLeaf 16 1327024109648573640227853395885009422683427745810762813222645830428656210186222606019217416215557057630497182103881703131116728904195721035631181290243663231941061107769578161145580161327756851080287959877311175102871334198310256401678574925434880 (-537999951814825095819/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p25_2 : ChartTree 8 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p25_2_0

private theorem support_Hlawka330_advB1Span2Cap64p25_2 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p25_2.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p25_2_0_valid : leaf_Hlawka330_advB1Span2Cap64p25_2_0.Valid model_Hlawka330_advB1Span2Cap64p25_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p25_2) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p25_2_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p25_2 : tree_Hlawka330_advB1Span2Cap64p25_2.Valid model_Hlawka330_advB1Span2Cap64p25_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p25_2_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p25_2 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![true,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p25_2.orders model_Hlawka330_advB1Span2Cap64p25_2.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p25_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p25_2.orders model_Hlawka330_advB1Span2Cap64p25_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p25_2.orders model_Hlawka330_advB1Span2Cap64p25_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p25_2.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p25_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p25_2.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p25_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p25_2.signs i (model_Hlawka330_advB1Span2Cap64p25_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p25_2 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p25_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p25_2 valid_Hlawka330_advB1Span2Cap64p25_2
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (67/20 : ℝ)≤p) (hb : p≤(17/5 : ℝ))
    (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![0,1,2]]]
    let S : Fin 3 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,true],![true,false,false]],![![true,true,true],![true,false,true],![false,false,false]],![![true,true,true],![true,false,false],![true,false,true]]]
    OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p25_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p25_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p25_2 p ha hb X h

#print axioms solution
