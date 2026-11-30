-- Prove2me | solution 1 for Hlawka330.advB0Span2p127
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:42:33.008547+00:00
-- url     : https://prove2.me/submissions/c0566b4b-1f9a-4a5b-b4d0-5119fd6050ce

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
private def cap_adv330B0Span2p127_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p127_0_0_valid : cap_adv330B0Span2p127_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p127_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p127_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(1245071/100000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p127_0_1_valid : cap_adv330B0Span2p127_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p127_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p127_0_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4882441453821/5000000000000:ℚ),(2129951/20000000:ℚ),(154531/12500000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p127_0_2_valid : cap_adv330B0Span2p127_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p127_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p127_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4882441462879/5000000000000:ℚ),(5907029/100000000:ℚ),(2129951/20000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p127_0_3_valid : cap_adv330B0Span2p127_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p127_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p127_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p127_0_4_valid : cap_adv330B0Span2p127_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p127_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p127_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p127_0_5_valid : cap_adv330B0Span2p127_0_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p127_0_5) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p127_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p127_0_6_valid : cap_adv330B0Span2p127_0_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p127_0_6) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p127_0 : ChartReplay 64 38 7 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 144405494607947962549234446659332101288864484098894100455893851305105102162681958398687069267621140370861065803865038115941904483883375251331342085957394322515600013643202532630746712966241084371156931339420477451918608765450593063299134960804264673297030087139146581607835087824569349986517485927772686788770488108754946587153196591665244752396397778167225085681269779911543763369738813929277947098110986025069832812631605905983694991787114019057130393336545372831643172573943451485178443066373436922768263626596688892986493559386650097327449756517373710360342397367136070129112587229092821967415153810826250613922640338632252141435918044396750512794128601775536215339575689705079243970306606399203884605828007493413402120232792334108097054970725575669003595556757133559561442475395413240079812668076767116748817647871672781653741039146263851350460259903731307425339921384725483094580766980153811540813549257172047205562974627130137933248948428829134107464694010156012240432985804468 j.val
  caps := ![cap_adv330B0Span2p127_0_0,cap_adv330B0Span2p127_0_1,cap_adv330B0Span2p127_0_2,cap_adv330B0Span2p127_0_3,cap_adv330B0Span2p127_0_4,cap_adv330B0Span2p127_0_5,cap_adv330B0Span2p127_0_6]
  extra := asRow 0 0

private def leaf_adv330B0Span2p127_0_0 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 3640370572858398303351091595825690766697352954336165921117189756853982015161860897468560002819743759881689416396495054445624870573794454416285953660955704239821289565769827215454950025627874321846052203200227438905917371494481895992075067715985536 (-2096429711136849583557/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p127_0_1 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 3601863727198047014750020664517546750885151996884879583471321564880009508361484904114722498372125238693084122973416878233415145083853726876525307015587730346218479995571658658967008834915831274654359103276123066292085803540262745120570871370064002 (-414850837377725684643/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p127_0_2 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 3580442782926283209101837921158256559646072429168666281092701800794496720104335787410562763209109665379814048634883044913012937545319435896185265183752499751291412659046391417838125351461310356183238355405602115370465975034180111518984191966900352 (-1030959110921141637/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p127_0_3 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 3334330667952364661532816228113963630971594611309630617492453097180175066992253501507890168623704229300887238682420446072992504846781082329823203445125410569757986100081998030543640219226264389201072848306127789965661458084357429827444958656794752 (-1920186292888495449/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p127_0_4 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 3105332923663031467181784856207186272514589214403157266296413137484258089801605396345080095562077611874063818252302348314049009897073134867846793688794654889196468854838924200600825758258450681940503909507482060232232504853633813317468245996454018 (-1788310311483828469443/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p127_0_5 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 3280697197128643491377087580009534854963105994963538967897313153648006098344894085642450184491271187603231085850827676175397941786663607187345162977992063430783544424154375156372110112447877548593245767497513448477186122175257470097872800628519040 (-59040614583733707/15625000000000000:ℚ) true)
private def leaf_adv330B0Span2p127_0_6 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 3095232262284581419999553271774975845480492225052152872325518297178419895778259993992780232083544450066737759121132933238156371407053563576339954527803410949488257351256968336909641067252184329585960071523125803460616592102529133788238102151328006 (-1782493516097567334783/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p127_0_7 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 3555804078892821241299531478018405019513508099268482252617686872645106627085476494395985372157177005265535804758073389021750850771779628933262707713143954622922184167595973990890422890765750047394455337996664145471579982131649353275568582197997696 (-1023864610493095023/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p127_0_8 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 3512761446649159933350607899167147060057987182488439169759864526935486832851650899836410650610884116398972399901016725113939886016215088414260584765694565136090758814931148944064421918509837259503798632275044034816480628525567678081123156079235206 (-1011470845940704095561/250000000000000000000:ℚ) true)

private def tree_adv330B0Span2p127_0 : ChartTree 38 7 :=
  .split 1 true
    (.split 1 false
      (.split 2 true
        (.split 2 false
          (.split 0 true
            (.split 0 false
              (.split 1 true
                (.split 1 false
                  (.leaf leaf_adv330B0Span2p127_0_0)
                  (.leaf leaf_adv330B0Span2p127_0_1))
                (.leaf leaf_adv330B0Span2p127_0_2))
              (.leaf leaf_adv330B0Span2p127_0_3))
            (.leaf leaf_adv330B0Span2p127_0_4))
          (.leaf leaf_adv330B0Span2p127_0_5))
        (.leaf leaf_adv330B0Span2p127_0_6))
      (.leaf leaf_adv330B0Span2p127_0_7))
    (.leaf leaf_adv330B0Span2p127_0_8)

private theorem support_adv330B0Span2p127_0 : ∀ j, ((model_adv330B0Span2p127_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p127_0_0_valid : leaf_adv330B0Span2p127_0_0.Valid model_adv330B0Span2p127_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p127_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false) leaf_adv330B0Span2p127_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p127_0_1_valid : leaf_adv330B0Span2p127_0_1.Valid model_adv330B0Span2p127_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p127_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true) leaf_adv330B0Span2p127_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p127_0_2_valid : leaf_adv330B0Span2p127_0_2.Valid model_adv330B0Span2p127_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p127_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true) leaf_adv330B0Span2p127_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p127_0_3_valid : leaf_adv330B0Span2p127_0_3.Valid model_adv330B0Span2p127_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p127_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 0 false true) leaf_adv330B0Span2p127_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p127_0_4_valid : leaf_adv330B0Span2p127_0_4.Valid model_adv330B0Span2p127_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p127_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true true) leaf_adv330B0Span2p127_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p127_0_5_valid : leaf_adv330B0Span2p127_0_5.Valid model_adv330B0Span2p127_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p127_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_adv330B0Span2p127_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p127_0_6_valid : leaf_adv330B0Span2p127_0_6.Valid model_adv330B0Span2p127_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p127_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true true) leaf_adv330B0Span2p127_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p127_0_7_valid : leaf_adv330B0Span2p127_0_7.Valid model_adv330B0Span2p127_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p127_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv330B0Span2p127_0_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p127_0_8_valid : leaf_adv330B0Span2p127_0_8.Valid model_adv330B0Span2p127_0 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p127_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv330B0Span2p127_0_8 (by decide +kernel)

private theorem valid_adv330B0Span2p127_0 : tree_adv330B0Span2p127_0.Valid model_adv330B0Span2p127_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv330B0Span2p127_0_0_valid,leaf_adv330B0Span2p127_0_1_valid⟩,leaf_adv330B0Span2p127_0_2_valid⟩,leaf_adv330B0Span2p127_0_3_valid⟩,leaf_adv330B0Span2p127_0_4_valid⟩,leaf_adv330B0Span2p127_0_5_valid⟩,leaf_adv330B0Span2p127_0_6_valid⟩,leaf_adv330B0Span2p127_0_7_valid⟩,leaf_adv330B0Span2p127_0_8_valid⟩

theorem middlePrimal_replay_adv330B0Span2p127_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p127_0.orders model_adv330B0Span2p127_0.signs := by
    simpa only [model_adv330B0Span2p127_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p127_0.orders model_adv330B0Span2p127_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p127_0.orders model_adv330B0Span2p127_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p127_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p127_0_0_valid
    · exact cap_adv330B0Span2p127_0_1_valid
    · exact cap_adv330B0Span2p127_0_2_valid
    · exact cap_adv330B0Span2p127_0_3_valid
    · exact cap_adv330B0Span2p127_0_4_valid
    · exact cap_adv330B0Span2p127_0_5_valid
    · exact cap_adv330B0Span2p127_0_6_valid
  have hExtra : model_adv330B0Span2p127_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p127_0.extra.bound := by
    simp only [model_adv330B0Span2p127_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p127_0.signs i (model_adv330B0Span2p127_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p127_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p127_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p127_0 valid_adv330B0Span2p127_0
private def cap_adv330B0Span2p127_1_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4882441453821/5000000000000:ℚ),(154531/12500000:ℚ),(2129951/20000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p127_1_2_valid : cap_adv330B0Span2p127_1_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p127_1_2) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p127_1_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(1245071/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p127_1_3_valid : cap_adv330B0Span2p127_1_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p127_1_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p127_1_5 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4882441462879/5000000000000:ℚ),(2129951/20000000:ℚ),(5907029/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p127_1_5_valid : cap_adv330B0Span2p127_1_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p127_1_5) (p:=(33/10:ℚ)) (caps:=![⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p127_1_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p127_1_6_valid : cap_adv330B0Span2p127_1_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p127_1_6) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p127_1_8 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(5576667/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p127_1_8_valid : cap_adv330B0Span2p127_1_8.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p127_1_8) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p127_1_9 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(10199801/25000000:ℚ),(22264879/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p127_1_9_valid : cap_adv330B0Span2p127_1_9.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p127_1_9) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p127_1 : ChartReplay 64 42 13 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 9237385819989003538786591879837893997387246180362664832437394122552498566261800478138542479702762165419353848068239741505244812998599020218279966804637814121217330073858117589327381329144093046942825799314278558681652663439398447042189971414914170329465366675096034990295622015070816174158041991069466553530023631796538588038873382283530401994046294652953582814999149507504988366559555893489009852774335704865160166991788433325595661382450517442940050728864361712060601915390858664681152488202216185889354248384656081040360534214772999950498961071482025821634921298118835842932635772777160429207570749819596862741583683522954963470191703747636238512875529431286091920011866152565879093589046184119282007282500857341339221019559611146673588244520735809665959947927452685191670866175840432630137092202726629802470055750607123526218028657131905841220471077264759534345173804418740212101908616959499668751940441224852981471266420263797823996074011562312084620960305590502302030873897661455330452604385174744822553727536310941025828618127570784170396060962711844619295925514837188726919919403 j.val
  caps := ![cap_adv330B0Span2p127_0_1,cap_adv330B0Span2p127_0_0,cap_adv330B0Span2p127_1_2,cap_adv330B0Span2p127_1_3,cap_adv330B0Span2p127_0_2,cap_adv330B0Span2p127_1_5,cap_adv330B0Span2p127_1_6,cap_adv330B0Span2p127_0_3,cap_adv330B0Span2p127_1_8,cap_adv330B0Span2p127_1_9,cap_adv330B0Span2p127_0_6,cap_adv330B0Span2p127_0_4,cap_adv330B0Span2p127_0_5]
  extra := asRow 0 0

private def leaf_adv330B0Span2p127_1_0 : ReplayLeaf 42 13 := (decodeReplayLeaf 16 3640687772388725127374907697585082134545346663485123690202504402057528220998518851029547331796992702386711324944480288230958475336556179342434915354751164405281966005738297214365473603127825659374776831740796534244808687704971491795700268002345216 (-1048306179700977567/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p127_1_1 : ReplayLeaf 42 13 := (decodeReplayLeaf 16 3506875465283987231684551083943885167139156272349334119626463343033877452181365185490861629785396657116226691670097075290886612486717935198067180348142262055029165876151453773406178231521694679364629359378843045406909706285440002507809770877358210 (-1009776024213111219/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p127_1_2 : ReplayLeaf 42 13 := (decodeReplayLeaf 16 3618357060897775245694891209917160068002279210915028434384031784829588811729709809692812241693829873167157940216473210587036066412592751220586522240840257392921456000589167742559827557259957400431273181119165018046411815906356833236150160910876931 (-130234527837941907/31250000000000000:ℚ) true)
private def leaf_adv330B0Span2p127_1_3 : ReplayLeaf 42 13 := (decodeReplayLeaf 16 3535124716804333446845162288584926460559706780332553166757146945684558983135855748792112141391279168092917243945916063457310259479129129340611626145892591592997313412106598419884660665595059832316495732884788230987804693310040880825660118516125824 (-2035820346466262559/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p127_1_4 : ReplayLeaf 42 13 := (decodeReplayLeaf 16 3595198291411373404315736494557333389777159180856738544808700697693703385368779691376148751312001705093041696395504237580029191888610094275054121686402322572602977360278423914368051513523823894407945650394908695289700382119052498475851231367692545 (-20704157073303789/5000000000000000:ℚ) true)
private def leaf_adv330B0Span2p127_1_5 : ReplayLeaf 42 13 := (decodeReplayLeaf 16 3061644900553674882775328187716088708994097700841269686782757071388619278676539552130357528890916328523095386303461171483358063251815692082386230230481261794186576108748930338618917759826775796669303014596958420566572318119858358887051621516484736 (-881575540168429119/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p127_1_6 : ReplayLeaf 42 13 := (decodeReplayLeaf 16 3303457943456650908911766742347772687909470873847259751329958744422381894360450209313413897367490988877098587155965347537306353959521306699977906004532908993582280926966310257343356262599821359658414109258766101308772114146653296590263232659804290 (-951203601371097531/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p127_1_7 : ReplayLeaf 42 13 := (decodeReplayLeaf 16 3400245527390334446564518450726932707910681461166399024289867501435553129879354846084374278163673937283842355883392706388059597272598561471136918199517434143744318564734736257664119496191544803454008570051230751351533905856912038787021916052381826 (-489536399945553/125000000000000:ℚ) true)
private def leaf_adv330B0Span2p127_1_8 : ReplayLeaf 42 13 := (decodeReplayLeaf 16 3479426818293419703872360467292720191321366167338269427013940501922594600022940250057053377352821904822557573193186966770985999027839393486676100567119696351449502089584070363950555594358029798201149449033856280720692916039181041265267512698589312 (-400748961070142259/100000000000000000:ℚ) true)
private def leaf_adv330B0Span2p127_1_9 : ReplayLeaf 42 13 := (decodeReplayLeaf 16 3611431155797316952514038920289237999651107140465239605116854684862738275651721084852241689796550729281069511557067948049308998155257172482021617917305000920362776157166635640275429090575543829121376757016483981837091970003478816088252074766880902 (-2079763964473457649/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p127_1_10 : ReplayLeaf 42 13 := (decodeReplayLeaf 16 3623038892625323230130782466103805334822464146314003802565393025093861898005995410264069137969998187477311294166446552497392678124416721330424457814225371479938504005617013904211621774421149287039925074869939669119482340682837896435921552970424458 (-2086448640933909033/500000000000000000:ℚ) true)

private def tree_adv330B0Span2p127_1 : ChartTree 42 13 :=
  .split 2 true
    (.split 2 false
      (.split 0 false
        (.split 0 true
          (.split 1 false
            (.split 1 true
              (.split 2 true
                (.split 0 false
                  (.split 2 false
                    (.split 0 true
                      (.leaf leaf_adv330B0Span2p127_1_0)
                      (.leaf leaf_adv330B0Span2p127_1_1))
                    (.leaf leaf_adv330B0Span2p127_1_2))
                  (.leaf leaf_adv330B0Span2p127_1_3))
                (.leaf leaf_adv330B0Span2p127_1_4))
              (.leaf leaf_adv330B0Span2p127_1_5))
            (.leaf leaf_adv330B0Span2p127_1_6))
          (.leaf leaf_adv330B0Span2p127_1_7))
        (.leaf leaf_adv330B0Span2p127_1_8))
      (.leaf leaf_adv330B0Span2p127_1_9))
    (.leaf leaf_adv330B0Span2p127_1_10)

private theorem support_adv330B0Span2p127_1 : ∀ j, ((model_adv330B0Span2p127_1.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p127_1_0_valid : leaf_adv330B0Span2p127_1_0.Valid model_adv330B0Span2p127_1 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p127_1) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false) leaf_adv330B0Span2p127_1_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p127_1_1_valid : leaf_adv330B0Span2p127_1_1.Valid model_adv330B0Span2p127_1 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p127_1) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true true) leaf_adv330B0Span2p127_1_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p127_1_2_valid : leaf_adv330B0Span2p127_1_2.Valid model_adv330B0Span2p127_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p127_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_adv330B0Span2p127_1_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p127_1_3_valid : leaf_adv330B0Span2p127_1_3.Valid model_adv330B0Span2p127_1 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p127_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true) leaf_adv330B0Span2p127_1_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p127_1_4_valid : leaf_adv330B0Span2p127_1_4.Valid model_adv330B0Span2p127_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p127_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true true) leaf_adv330B0Span2p127_1_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p127_1_5_valid : leaf_adv330B0Span2p127_1_5.Valid model_adv330B0Span2p127_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p127_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_adv330B0Span2p127_1_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p127_1_6_valid : leaf_adv330B0Span2p127_1_6.Valid model_adv330B0Span2p127_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p127_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false true) leaf_adv330B0Span2p127_1_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p127_1_7_valid : leaf_adv330B0Span2p127_1_7.Valid model_adv330B0Span2p127_1 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p127_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true true) leaf_adv330B0Span2p127_1_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p127_1_8_valid : leaf_adv330B0Span2p127_1_8.Valid model_adv330B0Span2p127_1 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p127_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_adv330B0Span2p127_1_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p127_1_9_valid : leaf_adv330B0Span2p127_1_9.Valid model_adv330B0Span2p127_1 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p127_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_adv330B0Span2p127_1_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p127_1_10_valid : leaf_adv330B0Span2p127_1_10.Valid model_adv330B0Span2p127_1 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p127_1) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv330B0Span2p127_1_10 (by decide +kernel)

private theorem valid_adv330B0Span2p127_1 : tree_adv330B0Span2p127_1.Valid model_adv330B0Span2p127_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv330B0Span2p127_1_0_valid,leaf_adv330B0Span2p127_1_1_valid⟩,leaf_adv330B0Span2p127_1_2_valid⟩,leaf_adv330B0Span2p127_1_3_valid⟩,leaf_adv330B0Span2p127_1_4_valid⟩,leaf_adv330B0Span2p127_1_5_valid⟩,leaf_adv330B0Span2p127_1_6_valid⟩,leaf_adv330B0Span2p127_1_7_valid⟩,leaf_adv330B0Span2p127_1_8_valid⟩,leaf_adv330B0Span2p127_1_9_valid⟩,leaf_adv330B0Span2p127_1_10_valid⟩

theorem middlePrimal_replay_adv330B0Span2p127_1 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p127_1.orders model_adv330B0Span2p127_1.signs := by
    simpa only [model_adv330B0Span2p127_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p127_1.orders model_adv330B0Span2p127_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p127_1.orders model_adv330B0Span2p127_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p127_1.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p127_0_1_valid
    · exact cap_adv330B0Span2p127_0_0_valid
    · exact cap_adv330B0Span2p127_1_2_valid
    · exact cap_adv330B0Span2p127_1_3_valid
    · exact cap_adv330B0Span2p127_0_2_valid
    · exact cap_adv330B0Span2p127_1_5_valid
    · exact cap_adv330B0Span2p127_1_6_valid
    · exact cap_adv330B0Span2p127_0_3_valid
    · exact cap_adv330B0Span2p127_1_8_valid
    · exact cap_adv330B0Span2p127_1_9_valid
    · exact cap_adv330B0Span2p127_0_6_valid
    · exact cap_adv330B0Span2p127_0_4_valid
    · exact cap_adv330B0Span2p127_0_5_valid
  have hExtra : model_adv330B0Span2p127_1.extra.eval (chartPoint p X)≤model_adv330B0Span2p127_1.extra.bound := by
    simp only [model_adv330B0Span2p127_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p127_1.signs i (model_adv330B0Span2p127_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p127_1 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p127_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p127_1 valid_adv330B0Span2p127_1

private def model_adv330B0Span2p127_2 : ChartReplay 64 6 0 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 44519757120967255984413383914881368350147566667344053222509894408363824051021930309567886750981835331457747255481465967659788454469773256050135641981148008 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p127_2_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 3637486734756972155700473882970530042426092050446629200653828292130887172492506617246139242208873035921489110118813676219177180351901982598015682840005574839027771368155752234897552039925250737455417083077937754978706464959310865886550536463740962 (-104738444799420399627/25000000000000000000:ℚ) true)

private def tree_adv330B0Span2p127_2 : ChartTree 6 0 :=
  .leaf leaf_adv330B0Span2p127_2_0

private theorem support_adv330B0Span2p127_2 : ∀ j, ((model_adv330B0Span2p127_2.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p127_2_0_valid : leaf_adv330B0Span2p127_2_0.Valid model_adv330B0Span2p127_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p127_2) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p127_2_0 (by decide +kernel)

private theorem valid_adv330B0Span2p127_2 : tree_adv330B0Span2p127_2.Valid model_adv330B0Span2p127_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p127_2_0_valid

theorem middlePrimal_replay_adv330B0Span2p127_2 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p127_2.orders model_adv330B0Span2p127_2.signs := by
    simpa only [model_adv330B0Span2p127_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p127_2.orders model_adv330B0Span2p127_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p127_2.orders model_adv330B0Span2p127_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p127_2.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p127_2.extra.eval (chartPoint p X)≤model_adv330B0Span2p127_2.extra.bound := by
    simp only [model_adv330B0Span2p127_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p127_2.signs i (model_adv330B0Span2p127_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p127_2 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p127_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p127_2 valid_adv330B0Span2p127_2
private def model_adv330B0Span2p127_3 : ChartReplay 64 11 3 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 112016392115891068705130875134608149856013983427702259430452187887455395453834540234671387137729406876859316942191902604374882612277598306727986958060307411227262750814148255057003053171703572295037873872379003722822605155942491171267445362187064232099176194331472633288706121959721980 j.val
  caps := ![cap_adv330B0Span2p127_0_0,cap_adv330B0Span2p127_1_8,cap_adv330B0Span2p127_1_9]
  extra := asRow 0 0

private def leaf_adv330B0Span2p127_3_0 : ReplayLeaf 11 3 := (decodeReplayLeaf 16 3637933830334083238415861297903020693706521601400835508151361535498176555703702448213150703152474799831990174694254537462475319383544920789644292786495625082267695787127541337714269555821166756273615005839652152377411425632440876742866930409570560 (-2095026392491843149/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p127_3_1 : ReplayLeaf 11 3 := (decodeReplayLeaf 16 3417048663291876876038492539697709018939494425138626679536572442134307749127407162256920480554357024574193988058398205431664928940922946992436585680319942780170127844302128628464486662320745108921118255342259704509254953303416184053027860360904834 (-39356444712621219/10000000000000000:ℚ) true)
private def leaf_adv330B0Span2p127_3_2 : ReplayLeaf 11 3 := (decodeReplayLeaf 16 3489423265899423325070217833660089434515552355542236233791545082686515237236590041020359983611059005404689921758671454067194419362924424803745018519150952653611360945179847806725279032481313583562366580214249982137172424173295728250052548220846338 (-401900321643219711/100000000000000000:ℚ) true)

private def tree_adv330B0Span2p127_3 : ChartTree 11 3 :=
  .split 0 false
    (.split 0 true
      (.leaf leaf_adv330B0Span2p127_3_0)
      (.leaf leaf_adv330B0Span2p127_3_1))
    (.leaf leaf_adv330B0Span2p127_3_2)

private theorem support_adv330B0Span2p127_3 : ∀ j, ((model_adv330B0Span2p127_3.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p127_3_0_valid : leaf_adv330B0Span2p127_3_0.Valid model_adv330B0Span2p127_3 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p127_3) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 0 true false) leaf_adv330B0Span2p127_3_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p127_3_1_valid : leaf_adv330B0Span2p127_3_1.Valid model_adv330B0Span2p127_3 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p127_3) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 0 true true) leaf_adv330B0Span2p127_3_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p127_3_2_valid : leaf_adv330B0Span2p127_3_2.Valid model_adv330B0Span2p127_3 ((tailRatioRanges (1:ℚ)).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p127_3) (R:=(tailRatioRanges (1:ℚ)).bisect 0 false true) leaf_adv330B0Span2p127_3_2 (by decide +kernel)

private theorem valid_adv330B0Span2p127_3 : tree_adv330B0Span2p127_3.Valid model_adv330B0Span2p127_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv330B0Span2p127_3_0_valid,leaf_adv330B0Span2p127_3_1_valid⟩,leaf_adv330B0Span2p127_3_2_valid⟩

theorem middlePrimal_replay_adv330B0Span2p127_3 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p127_3.orders model_adv330B0Span2p127_3.signs := by
    simpa only [model_adv330B0Span2p127_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p127_3.orders model_adv330B0Span2p127_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p127_3.orders model_adv330B0Span2p127_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p127_3.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p127_0_0_valid
    · exact cap_adv330B0Span2p127_1_8_valid
    · exact cap_adv330B0Span2p127_1_9_valid
  have hExtra : model_adv330B0Span2p127_3.extra.eval (chartPoint p X)≤model_adv330B0Span2p127_3.extra.bound := by
    simp only [model_adv330B0Span2p127_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p127_3.signs i (model_adv330B0Span2p127_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p127_3 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p127_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p127_3 valid_adv330B0Span2p127_3
private def cap_adv330B0Span2p127_4_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p127_4_6_valid : cap_adv330B0Span2p127_4_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p127_4_6) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p127_4 : ChartReplay 64 42 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 11399648014649945419478671402754771951040829243671532374592033772833792247516321931181200219821924363678167121985063825106355411453030209767910886351106092295331984850346657279093726469202888803098728447144096255830717449705287882460786314112664873388800306729942655030334157202836515924394828899667545772404574290638454313237764306897635943047813194908882333344986257427316359397904759214974665635233376051900216234608585926400412406637374842602816139739327282756888407651213513490217576797677542382936854327562268207205960109198681247686182098979025805945909134234713370736309820551709993507705704175641508269395255118951356286264457759243828351418485380500986153261797195206283791959320862861950274400073512042563996469701661950079956714650925536045160711061906316798832384223602492019039437392522528079285944480675420441013225726201118838971694588615479769546566547546621272119779959673064357246034035111022628952367971753292020648766642037708041086801259613524767153754053050989243611447964828373338252256996394911670290279547658712587701610251053189747191052550588647739054545086368 j.val
  caps := ![cap_adv330B0Span2p127_0_0,cap_adv330B0Span2p127_0_1,cap_adv330B0Span2p127_0_2,cap_adv330B0Span2p127_1_6,cap_adv330B0Span2p127_0_3,cap_adv330B0Span2p127_0_4,cap_adv330B0Span2p127_4_6,cap_adv330B0Span2p127_0_5,cap_adv330B0Span2p127_0_6]
  extra := asRow 0 0

private def leaf_adv330B0Span2p127_4_0 : ReplayLeaf 42 9 := (decodeReplayLeaf 16 3640925971576180968801440613703644374317248424268960570277900947840773657462196267304953599051074666717076999288514870605063607365748096208338060839207409262346262931066046650454974325445591860861965742633627298156626811080486470360736912094118018 (-419349901299954232689/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p127_4_1 : ReplayLeaf 42 9 := (decodeReplayLeaf 16 3613329117546070142350821457153577408011346390178698071687935092585709899046816725130102257664536623029688016813820654400338673997092773313439448415217805158976373505365937171985890384767973454692747529125419106597808901359565049048181230141395074 (-130053557481414501/31250000000000000:ℚ) true)
private def leaf_adv330B0Span2p127_4_2 : ReplayLeaf 42 9 := (decodeReplayLeaf 16 3606658420279258023650239261772478076038162502177659771399857957344672254300247210881268806713995450263709615454036658180205914603967561784474867462100521727998352597770569295026293076806305015614659735107702731641098370218613761353204302882091138 (-33232246502703/8000000000000:ℚ) true)
private def leaf_adv330B0Span2p127_4_3 : ReplayLeaf 42 9 := (decodeReplayLeaf 16 3476912455913595136336861602364195763715765249829390847424224420917078379127478384829619974663584978489264700852682086726720408181629883228620648263660316483683577024786937627035665452534860265906599279544853697014419411856741597814387543435018370 (-500574220231915131/125000000000000000:ℚ) true)
private def leaf_adv330B0Span2p127_4_4 : ReplayLeaf 42 9 := (decodeReplayLeaf 16 3545334853435367000510470961030111909137657362406544365865559771422849728444569432966747040966956014359351793281191900299514277578431671578318573062501181977130197828961812023879556931495178497932351815580234211580272223004479914825704553503248512 (-510425048743645047/125000000000000000:ℚ) true)
private def leaf_adv330B0Span2p127_4_5 : ReplayLeaf 42 9 := (decodeReplayLeaf 16 3401245729555265970333676259570790633253410435244084997113833722321259157411634225915576591072109275046828824655313318921382000352179957123596657643436630944570358969683672842022625413753945979065775137191347797953672070892121779458571971805249664 (-783488635036239/200000000000000:ℚ) true)
private def leaf_adv330B0Span2p127_4_6 : ReplayLeaf 42 9 := (decodeReplayLeaf 16 3535737601099667316952320240350823272766420695725885416952422621651503147437377648332081308865352401423351909289007243384447459455990136733032603428729135162484216578399896886746920086170335320295765540444621185463629707330238639257591960083394690 (-2036173277908340433/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p127_4_7 : ReplayLeaf 42 9 := (decodeReplayLeaf 16 3532319384154081142868111390058299530658780524908361606280758443099915410689858328002578761234891756510996533747803511133733422304270494133897424701712833654346375419846937781847285757656787594358439505118798053871282451682484624557363784446357634 (-2091068983815565094091/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p127_4_8 : ReplayLeaf 42 9 := (decodeReplayLeaf 16 3173772512159511612906912449806841839162265624111829852998355905587685210721057252917611214447213379358269663978177070615474254000821407684305337989484364235040185799375155028048351935568899436405472556710731585222297393902752052053543337821790338 (-1827723509066270571/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p127_4_9 : ReplayLeaf 42 9 := (decodeReplayLeaf 16 3383136079575779571755452480908292507199156185998667735832385737608887796378008906822155578222867430920902210448888838221015311974545192128086791499663124900910706020790560301431804459708289785866425551086157691432042565022064545815135389810155650 (-1948292531708621541/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p127_4_10 : ReplayLeaf 42 9 := (decodeReplayLeaf 16 3522002507198258968113793942870950098361477546256893366808402388030990251171387562358626339968201827178743214690733091327638784943612368583654455023756260214590325140938138491694335679088824691360626552887111839574215225400959379340558514187559042 (-1014362637122512473/250000000000000000:ℚ) true)

private def tree_adv330B0Span2p127_4 : ChartTree 42 9 :=
  .split 1 true
    (.split 2 true
      (.split 0 true
        (.split 1 false
          (.split 2 false
            (.split 0 false
              (.split 1 true
                (.split 2 true
                  (.split 2 false
                    (.split 1 false
                      (.leaf leaf_adv330B0Span2p127_4_0)
                      (.leaf leaf_adv330B0Span2p127_4_1))
                    (.leaf leaf_adv330B0Span2p127_4_2))
                  (.leaf leaf_adv330B0Span2p127_4_3))
                (.leaf leaf_adv330B0Span2p127_4_4))
              (.leaf leaf_adv330B0Span2p127_4_5))
            (.leaf leaf_adv330B0Span2p127_4_6))
          (.leaf leaf_adv330B0Span2p127_4_7))
        (.leaf leaf_adv330B0Span2p127_4_8))
      (.leaf leaf_adv330B0Span2p127_4_9))
    (.leaf leaf_adv330B0Span2p127_4_10)

private theorem support_adv330B0Span2p127_4 : ∀ j, ((model_adv330B0Span2p127_4.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p127_4_0_valid : leaf_adv330B0Span2p127_4_0.Valid model_adv330B0Span2p127_4 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p127_4) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false) leaf_adv330B0Span2p127_4_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p127_4_1_valid : leaf_adv330B0Span2p127_4_1.Valid model_adv330B0Span2p127_4 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p127_4) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_adv330B0Span2p127_4_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p127_4_2_valid : leaf_adv330B0Span2p127_4_2.Valid model_adv330B0Span2p127_4 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p127_4) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false true) leaf_adv330B0Span2p127_4_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p127_4_3_valid : leaf_adv330B0Span2p127_4_3.Valid model_adv330B0Span2p127_4 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p127_4) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_adv330B0Span2p127_4_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p127_4_4_valid : leaf_adv330B0Span2p127_4_4.Valid model_adv330B0Span2p127_4 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p127_4) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true true) leaf_adv330B0Span2p127_4_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p127_4_5_valid : leaf_adv330B0Span2p127_4_5.Valid model_adv330B0Span2p127_4 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p127_4) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true) leaf_adv330B0Span2p127_4_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p127_4_6_valid : leaf_adv330B0Span2p127_4_6.Valid model_adv330B0Span2p127_4 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p127_4) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_adv330B0Span2p127_4_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p127_4_7_valid : leaf_adv330B0Span2p127_4_7.Valid model_adv330B0Span2p127_4 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p127_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true) leaf_adv330B0Span2p127_4_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p127_4_8_valid : leaf_adv330B0Span2p127_4_8.Valid model_adv330B0Span2p127_4 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p127_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true) leaf_adv330B0Span2p127_4_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p127_4_9_valid : leaf_adv330B0Span2p127_4_9.Valid model_adv330B0Span2p127_4 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p127_4) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) leaf_adv330B0Span2p127_4_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p127_4_10_valid : leaf_adv330B0Span2p127_4_10.Valid model_adv330B0Span2p127_4 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p127_4) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv330B0Span2p127_4_10 (by decide +kernel)

private theorem valid_adv330B0Span2p127_4 : tree_adv330B0Span2p127_4.Valid model_adv330B0Span2p127_4 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv330B0Span2p127_4_0_valid,leaf_adv330B0Span2p127_4_1_valid⟩,leaf_adv330B0Span2p127_4_2_valid⟩,leaf_adv330B0Span2p127_4_3_valid⟩,leaf_adv330B0Span2p127_4_4_valid⟩,leaf_adv330B0Span2p127_4_5_valid⟩,leaf_adv330B0Span2p127_4_6_valid⟩,leaf_adv330B0Span2p127_4_7_valid⟩,leaf_adv330B0Span2p127_4_8_valid⟩,leaf_adv330B0Span2p127_4_9_valid⟩,leaf_adv330B0Span2p127_4_10_valid⟩

theorem middlePrimal_replay_adv330B0Span2p127_4 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p127_4.orders model_adv330B0Span2p127_4.signs := by
    simpa only [model_adv330B0Span2p127_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p127_4.orders model_adv330B0Span2p127_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p127_4.orders model_adv330B0Span2p127_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p127_4.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p127_0_0_valid
    · exact cap_adv330B0Span2p127_0_1_valid
    · exact cap_adv330B0Span2p127_0_2_valid
    · exact cap_adv330B0Span2p127_1_6_valid
    · exact cap_adv330B0Span2p127_0_3_valid
    · exact cap_adv330B0Span2p127_0_4_valid
    · exact cap_adv330B0Span2p127_4_6_valid
    · exact cap_adv330B0Span2p127_0_5_valid
    · exact cap_adv330B0Span2p127_0_6_valid
  have hExtra : model_adv330B0Span2p127_4.extra.eval (chartPoint p X)≤model_adv330B0Span2p127_4.extra.bound := by
    simp only [model_adv330B0Span2p127_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p127_4.signs i (model_adv330B0Span2p127_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p127_4 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p127_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p127_4 valid_adv330B0Span2p127_4
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(67/20 : ℝ))
    (i : Fin 5) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 5 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 5 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![false,true,false]],![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![true,true,false]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p127_0 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p127_1 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p127_2 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p127_3 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p127_4 p ha hb X h

#print axioms solution
