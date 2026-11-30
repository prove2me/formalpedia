-- Prove2me | solution 1 for Hlawka350.advB0Span2p27
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:53:57.850075+00:00
-- url     : https://prove2.me/submissions/0086f97f-f474-4a1c-ac3d-7542a75805ac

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
private def cap_adv350B0Span2_81_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_81_0_valid : cap_adv350B0Span2_81_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_81_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_81_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(890377/100000000:ℚ),(890377/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_81_1_valid : cap_adv350B0Span2_81_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_81_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(78125000001/10000000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(78125000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_81_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(890377/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_81_2_valid : cap_adv350B0Span2_81_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_81_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_81_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9799572685057/10000000000000:ℚ),(890747/10000000:ℚ),(44273/5000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_81_3_valid : cap_adv350B0Span2_81_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_81_3) (p:=(7/2:ℚ)) (caps:=![⟨(78125000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(78125000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(78125000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_81_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1224946585231/1250000000000:ℚ),(4872883/100000000:ℚ),(890747/10000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_81_4_valid : cap_adv350B0Span2_81_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_81_4) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(78125000001/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(78125000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_81_5 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1224946585231/1250000000000:ℚ),(890747/10000000:ℚ),(4872883/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_81_5_valid : cap_adv350B0Span2_81_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_81_5) (p:=(7/2:ℚ)) (caps:=![⟨(78125000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_81_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_81_6_valid : cap_adv350B0Span2_81_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_81_6) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_81_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_81_7_valid : cap_adv350B0Span2_81_7.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_81_7) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_81_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_81_8_valid : cap_adv350B0Span2_81_8.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_81_8) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_81_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_81_9_valid : cap_adv350B0Span2_81_9.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_81_9) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_81_10 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_81_10_valid : cap_adv350B0Span2_81_10.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_81_10) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_81_11 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(10483721/50000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_81_11_valid : cap_adv350B0Span2_81_11.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_81_11) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B0Span2_81 : ChartReplay 64 59 12 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 945186894343852631793004267251084189611579121287269543255711982591938181379199614152338067687347041515970094268763409921752604790064684613596417138728420496821889649131149469857523965310805648496139054143178619862293967826860055139346555698313155053450928665246877265574787442538652423447372191154662860103744360429598374407018886935093182524095604953207626516301674480876912690111904118659628211097839747557758711290240746009911508569596058716856194388788323921242041108849712226417676454574405227393277069291150764397266269744883069730253100303994722372091241485380495033517511662829152398279702990208445229083531478538749901360413592190014998809109530900146157734201199424540922408618563760641831419081811426355069528122992012904400664541782192789041653938110778587811502207197865487556611032859778313848478828962253417313751787447364360954827704680997355357924312515365489858626139438682185320401602385932901091201898090217959260495375774572349549429636442993908021340502518383972561598196548602650738787508686554593967369191775449009227363709727639397137817150312880628649197845780578830607523693575772974969817468532749161386227917573219490532613907067282279852795135083654820036557801269365485187384753766171326600906681056531960410508232355527956605956201911282873391737975293320654137796951922204470290026852301812246065491568997385066237027252259560531769399581714321283083141081723603124292883969024387742730326322089043628546970260074203535220555128045165693972514128051469970354632694897789936720519616161192341419 j.val
  caps := ![cap_adv350B0Span2_81_0,cap_adv350B0Span2_81_1,cap_adv350B0Span2_81_2,cap_adv350B0Span2_81_3,cap_adv350B0Span2_81_4,cap_adv350B0Span2_81_5,cap_adv350B0Span2_81_6,cap_adv350B0Span2_81_7,cap_adv350B0Span2_81_8,cap_adv350B0Span2_81_9,cap_adv350B0Span2_81_10,cap_adv350B0Span2_81_11]
  extra := asRow 0 0

private def leaf_adv350B0Span2_81_0 : ReplayLeaf 59 12 := (decodeReplayLeaf 16 4028231026083299186465695277643425615222802253879194815998593868697909223673236091244545098915133924340304422106155555905849849883971665607352476590324095940533139045822768211058118487764300103937921932908430671082418545041932970541060407073529984 (-2319792141576410739/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_81_1 : ReplayLeaf 59 12 := (decodeReplayLeaf 16 4009803864010311029078020957102902523370685407667787039961843894989085227643640625143930961397452177802819883738230338598600034897323937304064236218002472180958934093291193016169724993049798801326523626976328018064402284282045283517521260707324032 (-577295059533490077/125000000000000000:ℚ) true)
private def leaf_adv350B0Span2_81_2 : ReplayLeaf 59 12 := (decodeReplayLeaf 16 3900407898285856844637101584846397583222411295370662155750957147922962915207051052717716203081215185978900924975157586619826437256426743576344411954302760126714398898715868168001955239254927181254961621144090533247743107444661197118610394242306176 (-898472360933151/200000000000000:ℚ) true)
private def leaf_adv350B0Span2_81_3 : ReplayLeaf 59 12 := (decodeReplayLeaf 16 4003198440353533557281854175120425106172988793505051339903363609117714044544748800930159784004372652612934572375805811665451810039221976132511499297406795563471468492824970401099538473817905647473093137762579916910279837633654412184102322268475520 (-57634407187957587/12500000000000000:ℚ) true)
private def leaf_adv350B0Span2_81_4 : ReplayLeaf 59 12 := (decodeReplayLeaf 16 3704144400583990979694155367593118221312688566696316279884566799479465672033165376865614565406790611970034605819753331930459386047956820274730425230148361331507030568478691069452755957839523575621078035896491097986998820617874770658746122784530560 (-213315597783689349/50000000000000000:ℚ) true)
private def leaf_adv350B0Span2_81_5 : ReplayLeaf 59 12 := (decodeReplayLeaf 16 3293418414226146030873381623108422401716524096302782446313443998169378782857453900094679470813416060346094804264211356885576177458620679549815237796658449229211380341677205257633171356830761210759182347479336510937621125749434341731160025207771266 (-948312829676988879/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_81_6 : ReplayLeaf 59 12 := (decodeReplayLeaf 16 3855442976459534835777828736124708987680402598334609718168499325884854702088539338019108870223657673922169053747718452611076128725599296106109477327423586759750959742124968943072050471790315879666592488812074221223032516134705854465466111419900034 (-91925048699462679663/20000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_81_7 : ReplayLeaf 59 12 := (decodeReplayLeaf 16 3953119125410261911739399740046431702312700064843531031142509881787899041605629154542678713488433093121140327471483938285189861553404280269013312847357096639202456689408713740860794689640992769255738765336119610826066817093872927561294710392541314 (-569134110079576863/125000000000000000:ℚ) true)
private def leaf_adv350B0Span2_81_8 : ReplayLeaf 59 12 := (decodeReplayLeaf 16 3986961174036185945629215450114948118467524383023447282625072603090713299430433253531705084841418336100602213082497610666343124293720581420310665872459178665406776207329704824360137698173089178152485454561910828052550939415609033010837340476043394 (-1148012745861618201/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_81_9 : ReplayLeaf 59 12 := (decodeReplayLeaf 16 2934264831058978865572625837062407107132078003297401706746479129921629821386756703267374521301700243353602390906122970937296271349419383647198053976892501813097850200408246242751683779638540193306950724585073012167599135699772666022171917933822082 (-1152541306670227587/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_81_10 : ReplayLeaf 59 12 := (decodeReplayLeaf 16 3937282200428201095981249957289500794597244414674998264806059718031295574693511801064443208706408424168810828003793925675695666487488593831075070031237426138663087481043222682140836122044166176244036989158593420915699048317935048786180710820352130 (-453483258164970537/100000000000000000:ℚ) true)

private def tree_adv350B0Span2_81 : ChartTree 59 12 :=
  .split 1 true
    (.split 2 false
      (.split 2 true
        (.split 1 false
          (.split 0 true
            (.split 0 false
              (.split 2 false
                (.split 1 true
                  (.split 1 false
                    (.leaf leaf_adv350B0Span2_81_0)
                    (.leaf leaf_adv350B0Span2_81_1))
                  (.leaf leaf_adv350B0Span2_81_2))
                (.leaf leaf_adv350B0Span2_81_3))
              (.leaf leaf_adv350B0Span2_81_4))
            (.leaf leaf_adv350B0Span2_81_5))
          (.leaf leaf_adv350B0Span2_81_6))
        (.leaf leaf_adv350B0Span2_81_7))
      (.split 1 false
        (.leaf leaf_adv350B0Span2_81_8)
        (.leaf leaf_adv350B0Span2_81_9)))
    (.leaf leaf_adv350B0Span2_81_10)

private theorem support_adv350B0Span2_81 : ∀ j, ((model_adv350B0Span2_81.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_81_0_valid : leaf_adv350B0Span2_81_0.Valid model_adv350B0Span2_81 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_81) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false) leaf_adv350B0Span2_81_0 (by decide +kernel)
private theorem leaf_adv350B0Span2_81_1_valid : leaf_adv350B0Span2_81_1.Valid model_adv350B0Span2_81 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_81) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false true) leaf_adv350B0Span2_81_1 (by decide +kernel)
private theorem leaf_adv350B0Span2_81_2_valid : leaf_adv350B0Span2_81_2.Valid model_adv350B0Span2_81 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_81) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_adv350B0Span2_81_2 (by decide +kernel)
private theorem leaf_adv350B0Span2_81_3_valid : leaf_adv350B0Span2_81_3.Valid model_adv350B0Span2_81 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_81) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) leaf_adv350B0Span2_81_3 (by decide +kernel)
private theorem leaf_adv350B0Span2_81_4_valid : leaf_adv350B0Span2_81_4.Valid model_adv350B0Span2_81 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_81) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv350B0Span2_81_4 (by decide +kernel)
private theorem leaf_adv350B0Span2_81_5_valid : leaf_adv350B0Span2_81_5.Valid model_adv350B0Span2_81 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_81) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_adv350B0Span2_81_5 (by decide +kernel)
private theorem leaf_adv350B0Span2_81_6_valid : leaf_adv350B0Span2_81_6.Valid model_adv350B0Span2_81 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_81) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true) leaf_adv350B0Span2_81_6 (by decide +kernel)
private theorem leaf_adv350B0Span2_81_7_valid : leaf_adv350B0Span2_81_7.Valid model_adv350B0Span2_81 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_81) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true true) leaf_adv350B0Span2_81_7 (by decide +kernel)
private theorem leaf_adv350B0Span2_81_8_valid : leaf_adv350B0Span2_81_8.Valid model_adv350B0Span2_81 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_81) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false false) leaf_adv350B0Span2_81_8 (by decide +kernel)
private theorem leaf_adv350B0Span2_81_9_valid : leaf_adv350B0Span2_81_9.Valid model_adv350B0Span2_81 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_81) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true) leaf_adv350B0Span2_81_9 (by decide +kernel)
private theorem leaf_adv350B0Span2_81_10_valid : leaf_adv350B0Span2_81_10.Valid model_adv350B0Span2_81 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_81) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B0Span2_81_10 (by decide +kernel)

private theorem valid_adv350B0Span2_81 : tree_adv350B0Span2_81.Valid model_adv350B0Span2_81 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B0Span2_81_0_valid,leaf_adv350B0Span2_81_1_valid⟩,leaf_adv350B0Span2_81_2_valid⟩,leaf_adv350B0Span2_81_3_valid⟩,leaf_adv350B0Span2_81_4_valid⟩,leaf_adv350B0Span2_81_5_valid⟩,leaf_adv350B0Span2_81_6_valid⟩,leaf_adv350B0Span2_81_7_valid⟩,⟨leaf_adv350B0Span2_81_8_valid,leaf_adv350B0Span2_81_9_valid⟩⟩,leaf_adv350B0Span2_81_10_valid⟩

theorem middlePrimal_replay_adv350B0Span2_81 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_81.orders model_adv350B0Span2_81.signs := by
    simpa only [model_adv350B0Span2_81,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_81.orders model_adv350B0Span2_81.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_81.orders model_adv350B0Span2_81.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_81.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B0Span2_81_0_valid
    · exact cap_adv350B0Span2_81_1_valid
    · exact cap_adv350B0Span2_81_2_valid
    · exact cap_adv350B0Span2_81_3_valid
    · exact cap_adv350B0Span2_81_4_valid
    · exact cap_adv350B0Span2_81_5_valid
    · exact cap_adv350B0Span2_81_6_valid
    · exact cap_adv350B0Span2_81_7_valid
    · exact cap_adv350B0Span2_81_8_valid
    · exact cap_adv350B0Span2_81_9_valid
    · exact cap_adv350B0Span2_81_10_valid
    · exact cap_adv350B0Span2_81_11_valid
  have hExtra : model_adv350B0Span2_81.extra.eval (chartPoint p X)≤model_adv350B0Span2_81.extra.bound := by
    simp only [model_adv350B0Span2_81,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_81.signs i (model_adv350B0Span2_81.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_81 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_81,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_81 valid_adv350B0Span2_81
private def model_adv350B0Span2_82 : ChartReplay 64 17 4 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 33381761029295925015552345232397557994402222750485022904377937699340119232962974539379372139469700861190582206872538833482466998844554488004487157066909092627149267082813478328902870247106544194257562070948606075471139827917530574103595809074852071863894613229438640985662017902067345808454670462384132716916103777006337211846232276073842045289069357465764168297529578719446317064587528393761167026112124433259383015353847704284006149462104 j.val
  caps := ![cap_adv350B0Span2_81_8,cap_adv350B0Span2_81_0,cap_adv350B0Span2_81_6,cap_adv350B0Span2_81_7]
  extra := asRow 0 0

private def leaf_adv350B0Span2_82_0 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 4018004558026291567101170407954988024088810251810088907618640575420028072816982343971775762641210575516881717686041860294518400486298783450291425868840557068870321223761568546023212723193704768512110431133667986133859943532567724106600024458055810 (-578475724463470071/125000000000000000:ℚ) true)
private def leaf_adv350B0Span2_82_1 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 3860466986724602237736142921960242102821642810112603225057687615492220192304772155222700135581465101669191231117744315104446498467420297077708100827356403950817158557622056285602482796386025979117142501472250644505231380586385247615459883141017730 (-8892718286938479/2000000000000000:ℚ) true)
private def leaf_adv350B0Span2_82_2 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 3718285461957864655814118253531138682166765052778707406068085493856544796532859981051972354779585027237530140351322856965529346461097568229703176751717747123150041844962463422628432342347532888939673285079640070066723724508041378801204164079153282 (-2141299580722693461/500000000000000000:ℚ) true)

private def tree_adv350B0Span2_82 : ChartTree 17 4 :=
  .split 1 true
    (.split 1 false
      (.leaf leaf_adv350B0Span2_82_0)
      (.leaf leaf_adv350B0Span2_82_1))
    (.leaf leaf_adv350B0Span2_82_2)

private theorem support_adv350B0Span2_82 : ∀ j, ((model_adv350B0Span2_82.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_82_0_valid : leaf_adv350B0Span2_82_0.Valid model_adv350B0Span2_82 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_82) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) leaf_adv350B0Span2_82_0 (by decide +kernel)
private theorem leaf_adv350B0Span2_82_1_valid : leaf_adv350B0Span2_82_1.Valid model_adv350B0Span2_82 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_82) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv350B0Span2_82_1 (by decide +kernel)
private theorem leaf_adv350B0Span2_82_2_valid : leaf_adv350B0Span2_82_2.Valid model_adv350B0Span2_82 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_82) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B0Span2_82_2 (by decide +kernel)

private theorem valid_adv350B0Span2_82 : tree_adv350B0Span2_82.Valid model_adv350B0Span2_82 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350B0Span2_82_0_valid,leaf_adv350B0Span2_82_1_valid⟩,leaf_adv350B0Span2_82_2_valid⟩

theorem middlePrimal_replay_adv350B0Span2_82 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_82.orders model_adv350B0Span2_82.signs := by
    simpa only [model_adv350B0Span2_82,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_82.orders model_adv350B0Span2_82.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_82.orders model_adv350B0Span2_82.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_82.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B0Span2_81_8_valid
    · exact cap_adv350B0Span2_81_0_valid
    · exact cap_adv350B0Span2_81_6_valid
    · exact cap_adv350B0Span2_81_7_valid
  have hExtra : model_adv350B0Span2_82.extra.eval (chartPoint p X)≤model_adv350B0Span2_82.extra.bound := by
    simp only [model_adv350B0Span2_82,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_82.signs i (model_adv350B0Span2_82.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_82 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_82,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_82 valid_adv350B0Span2_82
private def cap_adv350B0Span2_83_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_83_1_valid : cap_adv350B0Span2_83_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_83_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B0Span2_83 : ChartReplay 64 16 3 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 663540865956205687681682365958050148597124014122204176318359553653801623523065172691199412165619108106661745588408737379203287754188084845541075564952278394324636736557466216498807028757449125834267032588969859288897322635293458311728974721673966388536595932932450845995419146286444877031009523568207517931920762561550120144066889675036613208660978937359736951645896299848786836008881967402523260844895402201389144 j.val
  caps := ![cap_adv350B0Span2_81_8,cap_adv350B0Span2_83_1,cap_adv350B0Span2_81_11]
  extra := asRow 0 0

private def leaf_adv350B0Span2_83_0 : ReplayLeaf 16 3 := (decodeReplayLeaf 16 4027961857094435234826938877048875458462413731520839259325357527181907180847351017337960692230000330183602693826185748513414805672732311612117094195455155604658601989036252999036382847569735517236974065513787397633288539298071331467574660182036610 (-2319637131137299239/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_83_1 : ReplayLeaf 16 3 := (decodeReplayLeaf 16 3994329564406900433510127614695409571346513923292372454990944813471632354878833934329588424824293435582805264464993721515774620745487727909921844826397157046100459057303389351366840029183504225229599116889506132307117869344619392641260715433484416 (-2300268885123070419423/500000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_83_2 : ReplayLeaf 16 3 := (decodeReplayLeaf 16 3202159291477536525671007585528594693103018858571442834232388731227109318462982774545513708221673343123665700527339437191881257206601753928033403377381353641185305529026686248950190794567807493856382788865786460203529377920527035952194519927427200 (-579909027674145272889/125000000000000000000:ℚ) true)

private def tree_adv350B0Span2_83 : ChartTree 16 3 :=
  .split 1 false
    (.leaf leaf_adv350B0Span2_83_0)
    (.split 2 false
      (.leaf leaf_adv350B0Span2_83_1)
      (.leaf leaf_adv350B0Span2_83_2))

private theorem support_adv350B0Span2_83 : ∀ j, ((model_adv350B0Span2_83.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_83_0_valid : leaf_adv350B0Span2_83_0.Valid model_adv350B0Span2_83 ((tailRatioRanges (1:ℚ)).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_83) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false false) leaf_adv350B0Span2_83_0 (by decide +kernel)
private theorem leaf_adv350B0Span2_83_1_valid : leaf_adv350B0Span2_83_1.Valid model_adv350B0Span2_83 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_83) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false) leaf_adv350B0Span2_83_1 (by decide +kernel)
private theorem leaf_adv350B0Span2_83_2_valid : leaf_adv350B0Span2_83_2.Valid model_adv350B0Span2_83 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_83) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true) leaf_adv350B0Span2_83_2 (by decide +kernel)

private theorem valid_adv350B0Span2_83 : tree_adv350B0Span2_83.Valid model_adv350B0Span2_83 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv350B0Span2_83_0_valid,⟨leaf_adv350B0Span2_83_1_valid,leaf_adv350B0Span2_83_2_valid⟩⟩

theorem middlePrimal_replay_adv350B0Span2_83 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_83.orders model_adv350B0Span2_83.signs := by
    simpa only [model_adv350B0Span2_83,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_83.orders model_adv350B0Span2_83.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_83.orders model_adv350B0Span2_83.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_83.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B0Span2_81_8_valid
    · exact cap_adv350B0Span2_83_1_valid
    · exact cap_adv350B0Span2_81_11_valid
  have hExtra : model_adv350B0Span2_83.extra.eval (chartPoint p X)≤model_adv350B0Span2_83.extra.bound := by
    simp only [model_adv350B0Span2_83,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_83.signs i (model_adv350B0Span2_83.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_83 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_83,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_83 valid_adv350B0Span2_83
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (7/2 : ℝ)≤p) (hb : p≤(71/20 : ℝ))
    (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 3 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![false,false,false]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B0Span2_81 p ha hb X h
  · exact middlePrimal_replay_adv350B0Span2_82 p ha hb X h
  · exact middlePrimal_replay_adv350B0Span2_83 p ha hb X h

#print axioms solution
