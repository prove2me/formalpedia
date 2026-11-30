-- Prove2me | solution 1 for Hlawka320.advB0Span4p64
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T13:27:43.136146+00:00
-- url     : https://prove2.me/submissions/951bb118-33dd-4bf1-9e27-51dc75f629c7

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower320B0Span4N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10227267658717, 10227267658720), (10456112238340, 10456112238343), (10686520538523, 10686520538526),
  (10918479665483, 10918479665486), (11151977020449, 11151977020452), (11387000288730, 11387000288733), (11623537429321, 11623537429324),
  (11861576665044, 11861576665047), (12101106473168, 12101106473171), (12342115576493, 12342115576496), (12584592934857, 12584592934860),
  (12828527737053, 12828527737056), (13073909393121, 13073909393124), (13320727526993, 13320727526996), (13568971969483, 13568971969486),
  (13818632751585, 13818632751588), (14069700098074, 14069700098077), (14322164421383, 14322164421386), (14576016315754, 14576016315757),
  (14831246551631, 14831246551634), (15087846070298, 15087846070301), (15345805978736, 15345805978739), (15605117544699, 15605117544702),
  (15865772191983, 15865772191986), (16127761495897, 16127761495900), (16391077178904, 16391077178907), (16655711106445, 16655711106448),
  (16921655282918, 16921655282921), (17188901847814, 17188901847817), (17457443072011, 17457443072014), (17727271354189, 17727271354192),
  (17998379217400, 17998379217403), (18270759305749, 18270759305752), (18544404381207, 18544404381210), (18819307320536, 18819307320539),
  (19095461112321, 19095461112324), (19372858854117, 19372858854120), (19651493749685, 19651493749688), (19931359106336, 19931359106339),
  (20212448332355, 20212448332358), (20494754934524, 20494754934527), (20778272515721, 20778272515724), (21062994772605, 21062994772608),
  (21348915493376, 21348915493379), (21636028555603, 21636028555606), (21924327924136, 21924327924139), (22213807649073, 22213807649076),
  (22504461863799, 22504461863802), (22796284783084, 22796284783087), (23089270701245, 23089270701248), (23383413990359, 23383413990362),
  (23678709098538, 23678709098541), (23975150548250, 23975150548253), (24272732934702, 24272732934705), (24571450924255, 24571450924258),
  (24871299252905, 24871299252908), (25172272724793, 25172272724796), (25474366210772, 25474366210775), (25777574647005, 25777574647008),
  (26081893033608, 26081893033611), (26387316433338, 26387316433341), (26693839970305, 26693839970308), (27001458828732, 27001458828735),
  (27310168251745, 27310168251748)
]

def supportGridAdverse375BLower320B0Span4N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower320B0Span4N64[i.val]!⟩

theorem supportGridValidAdverse375BLower320B0Span4N64 : supportGridAdverse375BLower320B0Span4N64.Valid (129/89:ℚ) (129/89:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (16/5 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (75580566273/312500000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1677567971093/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (388080566273/312500000000 : ℝ) ^ (16/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(388080566273/312500000000:ℚ)) (y:=(2:ℚ)) (p:=(16/5:ℚ)) ⟨388080566273, 312500000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (14096146091829/10000000000000 : ℝ) ^ (16/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14096146091829/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(16/5:ℚ)) ⟨14096146091829, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (16/5 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(58151/50000:ℚ),(2309949/1000000:ℚ),(709413/1000000:ℚ),(75580566273/312500000000:ℚ),(1677567971093/10000000000000:ℚ)⟩
private def cap_adv320B0Span4p64_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(39062500081/39062500000:ℚ),(24185781/100000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p64_0_0_valid : cap_adv320B0Span4p64_0_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p64_0_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p64_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p64_0_1_valid : cap_adv320B0Span4p64_0_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p64_0_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p64_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(3066149/50000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p64_0_2_valid : cap_adv320B0Span4p64_0_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p64_0_2) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p64_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p64_0_3_valid : cap_adv320B0Span4p64_0_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p64_0_3) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p64_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(10452569/25000000:ℚ),(3066149/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p64_0_4_valid : cap_adv320B0Span4p64_0_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p64_0_4) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p64_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(4595667/20000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p64_0_5_valid : cap_adv320B0Span4p64_0_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p64_0_5) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p64_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(10452569/25000000:ℚ),(4595667/20000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p64_0_6_valid : cap_adv320B0Span4p64_0_6.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p64_0_6) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span4p64_0 : ChartReplay 64 20 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span4N64 (by decide) (129/89:ℚ) 34722389505482329859453770311191614167553172853609646175447398587514805462488748607656108136025660325674567149749054216813411733364079053909495450180475497565601768718175307048197488878649158618274451311306868879802522323167450861002824587507829168588636357425810208114840453768875670784311846496942083341672277198490993580936291695953953464957022707104869577414159892362923120675144490739795405067165593474012349067937253413801906496677707792849247826783937798998240638957377874666371607260713393116294796482337835590 j.val
  caps := ![cap_adv320B0Span4p64_0_0,cap_adv320B0Span4p64_0_1,cap_adv320B0Span4p64_0_2,cap_adv320B0Span4p64_0_3,cap_adv320B0Span4p64_0_4,cap_adv320B0Span4p64_0_5,cap_adv320B0Span4p64_0_6]
  extra := asRow 0 0

private def leaf_adv320B0Span4p64_0_0 : ReplayLeaf 20 7 := (decodeReplayLeaf 16 3453599071842531249011357585368485967972484953784714588424109533872294031159939099169205325723315732069774199388813657518570028004935826841313450538610158147006890689379676319582050366955371045418218678161422279793722009682484742421192476240744704 (-1988871049677394301253/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p64_0_1 : ReplayLeaf 20 7 := (decodeReplayLeaf 16 3179773803289897954479965973788337555730164377233187837724410734031708261522104230627579895168405204965190142921985482081209919616446792406128960855400954028667620710883282937034319702416328415471307114525967846149985428533328743166183703794126978 (-915589786233309561/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p64_0_2 : ReplayLeaf 20 7 := (decodeReplayLeaf 16 3323625535437415445827244202680341279327668345337413836791908464011554647671116145097247561451702471163878727103615202067078311711275103985107531039620045729214399076115120974060547172535443219419820772354571471454605182370751542202091505110298752 (-478505358228767589/125000000000000000:ℚ) true)
private def leaf_adv320B0Span4p64_0_3 : ReplayLeaf 20 7 := (decodeReplayLeaf 16 3199142874495394085008055884424704273471914407483671566785170656473357059971065419555927548394890996472725086515943251936994792300478963562645758741617272009137667390797091143980022099884872974483438839944487991257387235959340123391967361960931456 (-57572934037991007/15625000000000000:ℚ) true)
private def leaf_adv320B0Span4p64_0_4 : ReplayLeaf 20 7 := (decodeReplayLeaf 16 3328227272850975242567066110254157397907750963914979692597083935715831452910274099234281919591826038104470186526092062880139812057514419496652542782212879707957741402748967013861691048279433793026252430107278020896392859363212855781562618810282114 (-958335730233717213/250000000000000000:ℚ) true)

private def tree_adv320B0Span4p64_0 : ChartTree 20 7 :=
  .split 1 false
    (.split 2 true
      (.split 2 false
        (.split 1 true
          (.leaf leaf_adv320B0Span4p64_0_0)
          (.leaf leaf_adv320B0Span4p64_0_1))
        (.leaf leaf_adv320B0Span4p64_0_2))
      (.leaf leaf_adv320B0Span4p64_0_3))
    (.leaf leaf_adv320B0Span4p64_0_4)

private theorem support_adv320B0Span4p64_0 : ∀ j, ((model_adv320B0Span4p64_0.support j).witness).Valid supportGridAdverse375BLower320B0Span4N64 (129/89:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span4p64_0_0_valid : leaf_adv320B0Span4p64_0_0.Valid model_adv320B0Span4p64_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p64_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false) leaf_adv320B0Span4p64_0_0 (by decide +kernel)
private theorem leaf_adv320B0Span4p64_0_1_valid : leaf_adv320B0Span4p64_0_1.Valid model_adv320B0Span4p64_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p64_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true true) leaf_adv320B0Span4p64_0_1 (by decide +kernel)
private theorem leaf_adv320B0Span4p64_0_2_valid : leaf_adv320B0Span4p64_0_2.Valid model_adv320B0Span4p64_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p64_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_adv320B0Span4p64_0_2 (by decide +kernel)
private theorem leaf_adv320B0Span4p64_0_3_valid : leaf_adv320B0Span4p64_0_3.Valid model_adv320B0Span4p64_0 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p64_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true) leaf_adv320B0Span4p64_0_3 (by decide +kernel)
private theorem leaf_adv320B0Span4p64_0_4_valid : leaf_adv320B0Span4p64_0_4.Valid model_adv320B0Span4p64_0 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p64_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_adv320B0Span4p64_0_4 (by decide +kernel)

private theorem valid_adv320B0Span4p64_0 : tree_adv320B0Span4p64_0.Valid model_adv320B0Span4p64_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B0Span4p64_0_0_valid,leaf_adv320B0Span4p64_0_1_valid⟩,leaf_adv320B0Span4p64_0_2_valid⟩,leaf_adv320B0Span4p64_0_3_valid⟩,leaf_adv320B0Span4p64_0_4_valid⟩

theorem middlePrimal_replay_adv320B0Span4p64_0 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(129/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span4p64_0.orders model_adv320B0Span4p64_0.signs := by
    simpa only [model_adv320B0Span4p64_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span4p64_0.orders model_adv320B0Span4p64_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span4p64_0.orders model_adv320B0Span4p64_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span4p64_0.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span4p64_0_0_valid
    · exact cap_adv320B0Span4p64_0_1_valid
    · exact cap_adv320B0Span4p64_0_2_valid
    · exact cap_adv320B0Span4p64_0_3_valid
    · exact cap_adv320B0Span4p64_0_4_valid
    · exact cap_adv320B0Span4p64_0_5_valid
    · exact cap_adv320B0Span4p64_0_6_valid
  have hExtra : model_adv320B0Span4p64_0.extra.eval (chartPoint p X)≤model_adv320B0Span4p64_0.extra.bound := by
    simp only [model_adv320B0Span4p64_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span4p64_0.signs i (model_adv320B0Span4p64_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span4p64_0 p (16/5 : ℝ) (129/40:ℚ) (129/89:ℚ) supportGridAdverse375BLower320B0Span4N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span4N64,support_adv320B0Span4p64_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span4p64_0 valid_adv320B0Span4p64_0
private def cap_adv320B0Span4p64_1_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(1474207/100000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p64_1_1_valid : cap_adv320B0Span4p64_1_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p64_1_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p64_1_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1474207/100000000:ℚ),(1474207/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p64_1_2_valid : cap_adv320B0Span4p64_1_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p64_1_2) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p64_1_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4872823010887/5000000000000:ℚ),(1462393/100000000:ℚ),(5824183/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p64_1_3_valid : cap_adv320B0Span4p64_1_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p64_1_3) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p64_1_4 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4872823010887/5000000000000:ℚ),(5824183/50000000:ℚ),(1627757/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p64_1_4_valid : cap_adv320B0Span4p64_1_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p64_1_4) (p:=(16/5:ℚ)) (caps:=![⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p64_1_11 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(24185781/100000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p64_1_11_valid : cap_adv320B0Span4p64_1_11.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p64_1_11) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span4p64_1 : ChartReplay 64 57 12 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span4N64 (by decide) (129/89:ℚ) 152114263345612894041466886850203575221689847058169218562874575212861012222262136930496486930225291164386079221076222479541842238851435321292432971318988281605742475256310602756989789470218933895201011618430166102848312599416739324497841278480838507396264570259517230179976346833531492007871145572077687384777782896665789939938539386963824051865874269721644677568015867855685513412222521684932275767601284920729511054293174620271831438126965612087383960852381717207197230051777006975351304940946911854352964800170513887963076139929076871721365038360257477181470638256461083091614557467482629623375637814543466264141167747332435901431652278316400604290007233797093615323996679943991496474995528787064320324990339772849518174240852257417095081439167308397128472187087343060800168911033675304674452762923465711295828142120082609308157207483357930695624308915660594231276765767499661528455816148302740671771867925807229923933100570467716557474604602202487557389565083796933541154217336193142782543388197997249506589202213917105767316561789959274621040128961691667666757651191978312670120465087164522145874527024534711739637224435802607640348807588746139629268901209447859178257454605768578050458612383844360100997445640836832327778874919174240213535348745133349556871104264818836190539775194326175172006131573167626657677253941617556576836479493764873198670629920597396766552870844068533648852536984071550453745476421949687453769323858191386928143195155078073223539016040135362086 j.val
  caps := ![cap_adv320B0Span4p64_0_1,cap_adv320B0Span4p64_1_1,cap_adv320B0Span4p64_1_2,cap_adv320B0Span4p64_1_3,cap_adv320B0Span4p64_1_4,cap_adv320B0Span4p64_0_4,cap_adv320B0Span4p64_0_5,cap_adv320B0Span4p64_0_0,cap_adv320B0Span4p64_0_2,cap_adv320B0Span4p64_0_3,cap_adv320B0Span4p64_0_6,cap_adv320B0Span4p64_1_11]
  extra := asRow 0 0

private def leaf_adv320B0Span4p64_1_0 : ReplayLeaf 57 12 := (decodeReplayLeaf 16 3451684075400657476706251143946910635764138176951616524279170036298480001713425419138791223473965765519094412751207644673146174292792424569644897034609981076991068955689587800337374091641492874028764194088661965835119581394182428987827329414770818 (-124235514900651309/31250000000000000:ℚ) true)
private def leaf_adv320B0Span4p64_1_1 : ReplayLeaf 57 12 := (decodeReplayLeaf 16 3389026514966218737949323816606239460350945765862167934221803314118581393728952994403594090145821463140453103806216018700722338900383732648647519903499146620774890800321901133679801912917810169656228960451217260532355608620975365320360096870224002 (-121980299521849191/31250000000000000:ℚ) true)
private def leaf_adv320B0Span4p64_1_2 : ReplayLeaf 57 12 := (decodeReplayLeaf 16 3372457436790042101980497128665445123247384504217985265654088901343089060326274730627234094039489561940780281651065655235707299852435466213144290805033837311511696438887362281770653332646413520709059435160631324471932394872263331683784615432396930 (-971071437100656819/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p64_1_3 : ReplayLeaf 57 12 := (decodeReplayLeaf 16 3423351942544664776296431093338940296467907330350229803313308370861124445933718101147400171556873344224473466666193565268248097458499949229941200523582198455894584513038030832933973412139296451584400531124173486576738816245625293130694701281112194 (-492863051546606361/125000000000000000:ℚ) true)
private def leaf_adv320B0Span4p64_1_4 : ReplayLeaf 57 12 := (decodeReplayLeaf 16 3150981968142006978772649863202409473941691511772669489342896513732888597646115428291508315742522753945902277067249023493955279403079564184047414394401463122710131833312076621537877539143598824620626025786239444467536619527217668824307367862784128 (-907299395613131397/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p64_1_5 : ReplayLeaf 57 12 := (decodeReplayLeaf 16 2956914200708412819336958994378568069814294961959997713820725555254223756510423925746085373072093758582901444646055650576958259983691146569636947077651098622463249474768825447965627635408495823136113160377327628057178311257877260059241173402603650 (-851419201956087903/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p64_1_6 : ReplayLeaf 57 12 := (decodeReplayLeaf 16 3291261936683462320707362351947731873753580872060083469443440324447480073891834429815931214500843007425585996660652096829377467112214697770788587780483976689387009585111395557765776553735037876485465013561983858791191588660747319105714159514095744 (-2961537109554399/781250000000000:ℚ) true)
private def leaf_adv320B0Span4p64_1_7 : ReplayLeaf 57 12 := (decodeReplayLeaf 16 3364882285878045485028202844690009771180867232795497614455486515251141604902992232642951415297737851561074211258513471274982214434656801094822282386907583037790595750590567643859443985798285869543515781346169245600704636574083734060373321389269122 (-968890246299480117/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p64_1_8 : ReplayLeaf 57 12 := (decodeReplayLeaf 16 3410569984003187357585113500508461719865004258828262140093214423789445877820860325415199146691888260310920987840817817695537340091267332580561949089706318438478292016371471417585209446251715785844268307771618667020007019448279221158283718354030722 (-196409132085841690059/50000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p64_1_9 : ReplayLeaf 57 12 := (decodeReplayLeaf 16 3433773502117697287597232687973638644577037314259291153711978941920805834879885349916737860552224107519744733048534130862133942905115600752452177054040861306337538308382376157446111540679173257782143987544044613833113305390122882558832327324979330 (-9887269017743679/2500000000000000:ℚ) true)
private def leaf_adv320B0Span4p64_1_10 : ReplayLeaf 57 12 := (decodeReplayLeaf 16 3272692844881393130551354459088643150523513399956437643790112101858599361462984183683616801634638572248168204962371351398553812664322383414519406768014849618405836143278724489091172781336470444377380029570269462191702479442856932029827440823578752 (-58896566314090881/15625000000000000:ℚ) true)

private def tree_adv320B0Span4p64_1 : ChartTree 57 12 :=
  .split 2 true
    (.split 1 false
      (.split 2 false
        (.split 1 true
          (.split 0 true
            (.split 0 false
              (.split 2 false
                (.split 1 false
                  (.split 2 true
                    (.leaf leaf_adv320B0Span4p64_1_0)
                    (.leaf leaf_adv320B0Span4p64_1_1))
                  (.leaf leaf_adv320B0Span4p64_1_2))
                (.leaf leaf_adv320B0Span4p64_1_3))
              (.leaf leaf_adv320B0Span4p64_1_4))
            (.leaf leaf_adv320B0Span4p64_1_5))
          (.leaf leaf_adv320B0Span4p64_1_6))
        (.leaf leaf_adv320B0Span4p64_1_7))
      (.leaf leaf_adv320B0Span4p64_1_8))
    (.split 1 false
      (.leaf leaf_adv320B0Span4p64_1_9)
      (.leaf leaf_adv320B0Span4p64_1_10))

private theorem support_adv320B0Span4p64_1 : ∀ j, ((model_adv320B0Span4p64_1.support j).witness).Valid supportGridAdverse375BLower320B0Span4N64 (129/89:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span4p64_1_0_valid : leaf_adv320B0Span4p64_1_0.Valid model_adv320B0Span4p64_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p64_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false) leaf_adv320B0Span4p64_1_0 (by decide +kernel)
private theorem leaf_adv320B0Span4p64_1_1_valid : leaf_adv320B0Span4p64_1_1.Valid model_adv320B0Span4p64_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p64_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_adv320B0Span4p64_1_1 (by decide +kernel)
private theorem leaf_adv320B0Span4p64_1_2_valid : leaf_adv320B0Span4p64_1_2.Valid model_adv320B0Span4p64_1 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p64_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_adv320B0Span4p64_1_2 (by decide +kernel)
private theorem leaf_adv320B0Span4p64_1_3_valid : leaf_adv320B0Span4p64_1_3.Valid model_adv320B0Span4p64_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p64_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true) leaf_adv320B0Span4p64_1_3 (by decide +kernel)
private theorem leaf_adv320B0Span4p64_1_4_valid : leaf_adv320B0Span4p64_1_4.Valid model_adv320B0Span4p64_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p64_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false true) leaf_adv320B0Span4p64_1_4 (by decide +kernel)
private theorem leaf_adv320B0Span4p64_1_5_valid : leaf_adv320B0Span4p64_1_5.Valid model_adv320B0Span4p64_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p64_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_adv320B0Span4p64_1_5 (by decide +kernel)
private theorem leaf_adv320B0Span4p64_1_6_valid : leaf_adv320B0Span4p64_1_6.Valid model_adv320B0Span4p64_1 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p64_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_adv320B0Span4p64_1_6 (by decide +kernel)
private theorem leaf_adv320B0Span4p64_1_7_valid : leaf_adv320B0Span4p64_1_7.Valid model_adv320B0Span4p64_1 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p64_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv320B0Span4p64_1_7 (by decide +kernel)
private theorem leaf_adv320B0Span4p64_1_8_valid : leaf_adv320B0Span4p64_1_8.Valid model_adv320B0Span4p64_1 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p64_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true) leaf_adv320B0Span4p64_1_8 (by decide +kernel)
private theorem leaf_adv320B0Span4p64_1_9_valid : leaf_adv320B0Span4p64_1_9.Valid model_adv320B0Span4p64_1 (((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p64_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false false) leaf_adv320B0Span4p64_1_9 (by decide +kernel)
private theorem leaf_adv320B0Span4p64_1_10_valid : leaf_adv320B0Span4p64_1_10.Valid model_adv320B0Span4p64_1 (((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p64_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true) leaf_adv320B0Span4p64_1_10 (by decide +kernel)

private theorem valid_adv320B0Span4p64_1 : tree_adv320B0Span4p64_1.Valid model_adv320B0Span4p64_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B0Span4p64_1_0_valid,leaf_adv320B0Span4p64_1_1_valid⟩,leaf_adv320B0Span4p64_1_2_valid⟩,leaf_adv320B0Span4p64_1_3_valid⟩,leaf_adv320B0Span4p64_1_4_valid⟩,leaf_adv320B0Span4p64_1_5_valid⟩,leaf_adv320B0Span4p64_1_6_valid⟩,leaf_adv320B0Span4p64_1_7_valid⟩,leaf_adv320B0Span4p64_1_8_valid⟩,⟨leaf_adv320B0Span4p64_1_9_valid,leaf_adv320B0Span4p64_1_10_valid⟩⟩

theorem middlePrimal_replay_adv320B0Span4p64_1 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(129/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span4p64_1.orders model_adv320B0Span4p64_1.signs := by
    simpa only [model_adv320B0Span4p64_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span4p64_1.orders model_adv320B0Span4p64_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span4p64_1.orders model_adv320B0Span4p64_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span4p64_1.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span4p64_0_1_valid
    · exact cap_adv320B0Span4p64_1_1_valid
    · exact cap_adv320B0Span4p64_1_2_valid
    · exact cap_adv320B0Span4p64_1_3_valid
    · exact cap_adv320B0Span4p64_1_4_valid
    · exact cap_adv320B0Span4p64_0_4_valid
    · exact cap_adv320B0Span4p64_0_5_valid
    · exact cap_adv320B0Span4p64_0_0_valid
    · exact cap_adv320B0Span4p64_0_2_valid
    · exact cap_adv320B0Span4p64_0_3_valid
    · exact cap_adv320B0Span4p64_0_6_valid
    · exact cap_adv320B0Span4p64_1_11_valid
  have hExtra : model_adv320B0Span4p64_1.extra.eval (chartPoint p X)≤model_adv320B0Span4p64_1.extra.bound := by
    simp only [model_adv320B0Span4p64_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span4p64_1.signs i (model_adv320B0Span4p64_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span4p64_1 p (16/5 : ℝ) (129/40:ℚ) (129/89:ℚ) supportGridAdverse375BLower320B0Span4N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span4N64,support_adv320B0Span4p64_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span4p64_1 valid_adv320B0Span4p64_1
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (16/5 : ℝ)≤p) (hb : p≤(129/40 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![true,false,false]]]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span4p64_0 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span4p64_1 p ha hb X h

#print axioms solution
