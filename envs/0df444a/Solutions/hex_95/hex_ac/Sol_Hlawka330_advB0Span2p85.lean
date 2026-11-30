-- Prove2me | solution 1 for Hlawka330.advB0Span2p85
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:31:20.929299+00:00
-- url     : https://prove2.me/submissions/22c41b9c-043f-40d8-a970-0efda053fd38

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B0Span2N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10223477649556, 10223477649559), (10448423173084, 10448423173087), (10674823751849, 10674823751852),
  (10902666869347, 10902666869350), (11131940299822, 11131940299825), (11362632097386, 11362632097389), (11594730585690, 11594730585693),
  (11828224348120, 11828224348123), (12063102218483, 12063102218486), (12299353272145, 12299353272148), (12536966817608, 12536966817611),
  (12775932388473, 12775932388476), (13016239735805, 13016239735808), (13257878820831, 13257878820834), (13500839807988, 13500839807991),
  (13745113058283, 13745113058286), (13990689122948, 13990689122951), (14237558737375, 14237558737378), (14485712815324, 14485712815327),
  (14735142443371, 14735142443374), (14985838875600, 14985838875603), (15237793528514, 15237793528517), (15490997976162, 15490997976165),
  (15745443945467, 15745443945470), (16001123311737, 16001123311740), (16258028094367, 16258028094370), (16516150452704, 16516150452707),
  (16775482682082, 16775482682085), (17036017210001, 17036017210004), (17297746592466, 17297746592469), (17560663510457, 17560663510460),
  (17824760766533, 17824760766536), (18090031281565, 18090031281568), (18356468091590, 18356468091593), (18624064344776, 18624064344779),
  (18892813298502, 18892813298505), (19162708316539, 19162708316542), (19433742866335, 19433742866338), (19705910516385, 19705910516388),
  (19979204933711, 19979204933714), (20253619881407, 20253619881410), (20529149216286, 20529149216289), (20805786886596, 20805786886599),
  (21083526929815, 21083526929818), (21362363470522, 21362363470525), (21642290718334, 21642290718337), (21923302965910, 21923302965913),
  (22205394587026, 22205394587029), (22488560034703, 22488560034706), (22772793839397, 22772793839400), (23058090607252, 23058090607255),
  (23344445018396, 23344445018399), (23631851825303, 23631851825306), (23920305851190, 23920305851193), (24209801988478, 24209801988481),
  (24500335197289, 24500335197292), (24791900503988, 24791900503991), (25084492999777, 25084492999780), (25378107839321, 25378107839324),
  (25672740239415, 25672740239418), (25968385477698, 25968385477701), (26265038891391, 26265038891394), (26562695876083, 26562695876086),
  (26861351884541, 26861351884544)
]

def supportGridAdverse375BLower330B0Span2N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower330B0Span2N64[i.val]!⟩

theorem supportGridValidAdverse375BLower330B0Span2N64 : supportGridAdverse375BLower330B0Span2N64.Valid (67/47:ℚ) (67/47:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (33/10 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2337330834347/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (806462920343/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12337330834347/10000000000000 : ℝ) ^ (33/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12337330834347/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(33/10:ℚ)) ⟨12337330834347, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13950256675033/10000000000000 : ℝ) ^ (33/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13950256675033/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(33/10:ℚ)) ⟨13950256675033, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (33/10 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(119913/100000:ℚ),(444903/200000:ℚ),(22401/31250:ℚ),(2337330834347/10000000000000:ℚ),(806462920343/5000000000000:ℚ)⟩
private def cap_adv330B0Span2p85_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p85_0_0_valid : cap_adv330B0Span2p85_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p85_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p85_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p85_0_1_valid : cap_adv330B0Span2p85_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p85_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p85_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p85_0_2_valid : cap_adv330B0Span2p85_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p85_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p85_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(5576667/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p85_0_3_valid : cap_adv330B0Span2p85_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p85_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p85_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1336178964321/2000000000000:ℚ),(9738273/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p85_0_4_valid : cap_adv330B0Span2p85_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p85_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p85_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p85_0_5_valid : cap_adv330B0Span2p85_0_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p85_0_5) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p85_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p85_0_6_valid : cap_adv330B0Span2p85_0_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p85_0_6) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p85_0 : ChartReplay 64 30 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 223244713325979958044607976270849356067839150878714663899125124770313803186459377616412984874661184404691795589332240381138661612917459174454482793236707230013429181426945613636011559814758202933595544567648621468238338428709946487329085287531001381802288603986943909932531378142067149707616758158506580214001925755829431913029681476142436455381693341951357156265722642923536963496304263272359814853188797778106221354684912176910794281974430055118734907337675125007926559420745326693831209723494603164071835082096419067000200956429541167085043657594127316593972134079826776272254582371914467758876372637992805798960216169487662763269153413273523607622863964410992763158446824844784523786601471401751311617523791249495881798430348559776862438094200731738420330084171130410318821 j.val
  caps := ![cap_adv330B0Span2p85_0_0,cap_adv330B0Span2p85_0_1,cap_adv330B0Span2p85_0_2,cap_adv330B0Span2p85_0_3,cap_adv330B0Span2p85_0_4,cap_adv330B0Span2p85_0_5,cap_adv330B0Span2p85_0_6]
  extra := asRow 0 0

private def leaf_adv330B0Span2p85_0_0 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 401939914324645449722513184255455695852937390181230563793722756428665806990020734262575332474435536193990138707865795708100329971889348028537027137347932492590360509906769894845371862548576340003153354886960358330838994531737664553813390018347264 (-103785551086690365963/25000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p85_0_1 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 3503655074782219170623072908444066885004628975562980317756345104111580251298074615392201539258419715617135836486273404814888741013451242725745281010960469877101418962389898946892959775736456507907668650108204410679537213526728653854668637900906625 (-504424367812932591879/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p85_0_2 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 489063826247613399985420800464572077501842907193773401900327954099941008060230555125858501240544605394752225121214782557261147569704237150396532716399003024671682272983976738883252354862619284877614584001511052778725536080768962760620168224297090 (-208012585300804303833/50000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p85_0_3 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 1044203142640426451382866309654589224558801616908108626202211060491053599923627253426677249874337164692732693933448447571771387204668885216031792943261713783243445493558032822685883874253718465429346248662267476106384088117667073414968802714861696 (-205763805436173176769/50000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p85_0_4 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 1429755785651335378182177786714743404850230060164054338665354539915214642373841752006272300062224955286324539258750523085477915258016807947257847148013716514008957361172512749625790361755308060441192750501485877260755471987264894634970218957439106 (-1033177689032262358293/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p85_0_5 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 3182507011987162761446061561762556992783593515257895725980649111726579488327638550901108334877935690088912123513479059629306650743120737109735381617703279295546022917643316895991661526650319400427749444145458666698618495845804646629674631599849602 (-63435117770644947729/15625000000000000000:ℚ) true)
private def leaf_adv330B0Span2p85_0_6 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 717493226494269797496346060116309574088000489169733218441741431691137961174775085678037464763270300896749472914884674614417398015044331509478989063793540954474645657958209525413144223641932618310896919571399769867560789056146604364076651138736258 (-2071169310347369790471/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p85_0_7 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 3004349726069841744374697668529491349443989657069982796628504257957156761754364305533692078478872499838182044374392357196615825253718453606509614502133733669830519563119923926701588861937758586140856674632474334113686210019830126264511238617145474 (-2093608949324719654149/500000000000000000000:ℚ) true)

private def tree_adv330B0Span2p85_0 : ChartTree 30 7 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv330B0Span2p85_0_0)
          (.leaf leaf_adv330B0Span2p85_0_1))
        (.leaf leaf_adv330B0Span2p85_0_2))
      (.split 0 false
        (.split 1 true
          (.leaf leaf_adv330B0Span2p85_0_3)
          (.leaf leaf_adv330B0Span2p85_0_4))
        (.split 1 true
          (.leaf leaf_adv330B0Span2p85_0_5)
          (.leaf leaf_adv330B0Span2p85_0_6))))
    (.leaf leaf_adv330B0Span2p85_0_7)

private theorem support_adv330B0Span2p85_0 : ∀ j, ((model_adv330B0Span2p85_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p85_0_0_valid : leaf_adv330B0Span2p85_0_0.Valid model_adv330B0Span2p85_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p85_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_adv330B0Span2p85_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p85_0_1_valid : leaf_adv330B0Span2p85_0_1.Valid model_adv330B0Span2p85_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p85_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_adv330B0Span2p85_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p85_0_2_valid : leaf_adv330B0Span2p85_0_2.Valid model_adv330B0Span2p85_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p85_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_adv330B0Span2p85_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p85_0_3_valid : leaf_adv330B0Span2p85_0_3.Valid model_adv330B0Span2p85_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p85_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true false) leaf_adv330B0Span2p85_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p85_0_4_valid : leaf_adv330B0Span2p85_0_4.Valid model_adv330B0Span2p85_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p85_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true) leaf_adv330B0Span2p85_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p85_0_5_valid : leaf_adv330B0Span2p85_0_5.Valid model_adv330B0Span2p85_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p85_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false) leaf_adv330B0Span2p85_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p85_0_6_valid : leaf_adv330B0Span2p85_0_6.Valid model_adv330B0Span2p85_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p85_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true) leaf_adv330B0Span2p85_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p85_0_7_valid : leaf_adv330B0Span2p85_0_7.Valid model_adv330B0Span2p85_0 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p85_0) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv330B0Span2p85_0_7 (by decide +kernel)

private theorem valid_adv330B0Span2p85_0 : tree_adv330B0Span2p85_0.Valid model_adv330B0Span2p85_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p85_0_0_valid,leaf_adv330B0Span2p85_0_1_valid⟩,leaf_adv330B0Span2p85_0_2_valid⟩,⟨⟨leaf_adv330B0Span2p85_0_3_valid,leaf_adv330B0Span2p85_0_4_valid⟩,⟨leaf_adv330B0Span2p85_0_5_valid,leaf_adv330B0Span2p85_0_6_valid⟩⟩⟩,leaf_adv330B0Span2p85_0_7_valid⟩

theorem middlePrimal_replay_adv330B0Span2p85_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![true,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p85_0.orders model_adv330B0Span2p85_0.signs := by
    simpa only [model_adv330B0Span2p85_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p85_0.orders model_adv330B0Span2p85_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p85_0.orders model_adv330B0Span2p85_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p85_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p85_0_0_valid
    · exact cap_adv330B0Span2p85_0_1_valid
    · exact cap_adv330B0Span2p85_0_2_valid
    · exact cap_adv330B0Span2p85_0_3_valid
    · exact cap_adv330B0Span2p85_0_4_valid
    · exact cap_adv330B0Span2p85_0_5_valid
    · exact cap_adv330B0Span2p85_0_6_valid
  have hExtra : model_adv330B0Span2p85_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p85_0.extra.bound := by
    simp only [model_adv330B0Span2p85_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p85_0.signs i (model_adv330B0Span2p85_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p85_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p85_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p85_0 valid_adv330B0Span2p85_0
private def cap_adv330B0Span2p85_1_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(10199801/25000000:ℚ),(22264879/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p85_1_4_valid : cap_adv330B0Span2p85_1_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p85_1_4) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p85_1 : ChartReplay 64 30 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 222653441337122635473115383763664261793316777776760889738742169479303578156997892479530917232358134550585421258509144117344266850250066401743296854133997340561100566637081093678097965163101061113114102792303070768448122685954416666525077645789598435117622567163077338952811621768999691506377051288499761145788340605648071339550803706505702612712551314352053614108222107257459258151860189153208738965445401525886258752188492059609250844116405949787568527568242568736582719493275424747065071681074757842095844899375746107711327447021876959584279258585848128839953716183862320560394432557407051737296431522309751170821990385503346906902247014095034219474768073239648992748260411386550123756506813929923139547974324590026610908956325082644272048050689320534140218540372942277683501 j.val
  caps := ![cap_adv330B0Span2p85_0_0,cap_adv330B0Span2p85_0_1,cap_adv330B0Span2p85_0_2,cap_adv330B0Span2p85_0_3,cap_adv330B0Span2p85_1_4,cap_adv330B0Span2p85_0_4,cap_adv330B0Span2p85_0_5]
  extra := asRow 0 0

private def leaf_adv330B0Span2p85_1_0 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 2048953987386746591241585980400993776060319492421551456387364505874866251428586044126567167462530801781091956921461636260144741107107584278971349032550100907679490975961378852056543319297322847517534556553279008668591991325032189734297527865925888 (-64885373369709792429/15625000000000000000:ℚ) true)
private def leaf_adv330B0Span2p85_1_1 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 3515615539154952304950222491414668172944991762549347162081786568935337809358326784001411976100231654473300434607809990225747416265552701607142187547269041500778114147200723959099225793436021578526644466075702539548727608209351552457186143279145090 (-1012292654784926727/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p85_1_2 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 491881036298573895400422824416123489070244806142814823863930980553145100997628383054866917839152946460855956327254065968953061592203612809199726571134512211925143010792134538004042592587080806473213459659547645625284214070728502220042055404900482 (-415937803961892201/100000000000000000:ℚ) true)
private def leaf_adv330B0Span2p85_1_3 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 1634084611466808567015102368789699867732059044792512846376277972806324546252153256286413684717557736199610500008203053163986052729513704696256494379667233189140892660779664760488416014612360393703400293160957715535992184092199044395269353584992386 (-2097026400164776768263/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p85_1_4 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 1287592988628258397866980251489160863282229316898191242053965739759144086226097051907013213096794422839869273866225605268669290468239149916476258923685963073516468778879455117991617048944879498448005641950478795978496847737505065621667965184532610 (-25607946156049486593/6250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p85_1_5 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 617124710434679585680351422311886070715539406552136938787151286098457180884038054287141112616971861547909508915454823460732978316203713945641243612700063096337014610589082714046089789527157010477962154987686829982810610021651467536282586906501250 (-2066817798880918081851/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p85_1_6 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 2990961160543491698857124073845395452966260376600906673931475507545039230208691086932755311448627457860582974394306889419924973160572882718622415088351255785600235475818980522272702832695160522718606015570941720676202844698074966044850779773542530 (-2093475660980396214711/500000000000000000000:ℚ) true)

private def tree_adv330B0Span2p85_1 : ChartTree 30 7 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv330B0Span2p85_1_0)
          (.leaf leaf_adv330B0Span2p85_1_1))
        (.leaf leaf_adv330B0Span2p85_1_2))
      (.split 0 false
        (.leaf leaf_adv330B0Span2p85_1_3)
        (.split 1 true
          (.leaf leaf_adv330B0Span2p85_1_4)
          (.leaf leaf_adv330B0Span2p85_1_5))))
    (.leaf leaf_adv330B0Span2p85_1_6)

private theorem support_adv330B0Span2p85_1 : ∀ j, ((model_adv330B0Span2p85_1.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p85_1_0_valid : leaf_adv330B0Span2p85_1_0.Valid model_adv330B0Span2p85_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p85_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_adv330B0Span2p85_1_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p85_1_1_valid : leaf_adv330B0Span2p85_1_1.Valid model_adv330B0Span2p85_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p85_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_adv330B0Span2p85_1_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p85_1_2_valid : leaf_adv330B0Span2p85_1_2.Valid model_adv330B0Span2p85_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p85_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_adv330B0Span2p85_1_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p85_1_3_valid : leaf_adv330B0Span2p85_1_3.Valid model_adv330B0Span2p85_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p85_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv330B0Span2p85_1_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p85_1_4_valid : leaf_adv330B0Span2p85_1_4.Valid model_adv330B0Span2p85_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p85_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false) leaf_adv330B0Span2p85_1_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p85_1_5_valid : leaf_adv330B0Span2p85_1_5.Valid model_adv330B0Span2p85_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p85_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true) leaf_adv330B0Span2p85_1_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p85_1_6_valid : leaf_adv330B0Span2p85_1_6.Valid model_adv330B0Span2p85_1 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p85_1) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv330B0Span2p85_1_6 (by decide +kernel)

private theorem valid_adv330B0Span2p85_1 : tree_adv330B0Span2p85_1.Valid model_adv330B0Span2p85_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p85_1_0_valid,leaf_adv330B0Span2p85_1_1_valid⟩,leaf_adv330B0Span2p85_1_2_valid⟩,⟨leaf_adv330B0Span2p85_1_3_valid,⟨leaf_adv330B0Span2p85_1_4_valid,leaf_adv330B0Span2p85_1_5_valid⟩⟩⟩,leaf_adv330B0Span2p85_1_6_valid⟩

theorem middlePrimal_replay_adv330B0Span2p85_1 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p85_1.orders model_adv330B0Span2p85_1.signs := by
    simpa only [model_adv330B0Span2p85_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p85_1.orders model_adv330B0Span2p85_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p85_1.orders model_adv330B0Span2p85_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p85_1.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p85_0_0_valid
    · exact cap_adv330B0Span2p85_0_1_valid
    · exact cap_adv330B0Span2p85_0_2_valid
    · exact cap_adv330B0Span2p85_0_3_valid
    · exact cap_adv330B0Span2p85_1_4_valid
    · exact cap_adv330B0Span2p85_0_4_valid
    · exact cap_adv330B0Span2p85_0_5_valid
  have hExtra : model_adv330B0Span2p85_1.extra.eval (chartPoint p X)≤model_adv330B0Span2p85_1.extra.bound := by
    simp only [model_adv330B0Span2p85_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p85_1.signs i (model_adv330B0Span2p85_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p85_1 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p85_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p85_1 valid_adv330B0Span2p85_1
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(67/20 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,0,1]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![false,true,false]],![![true,true,true],![true,true,false],![false,false,false]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p85_0 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p85_1 p ha hb X h

#print axioms solution
