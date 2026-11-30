-- Prove2me | solution 1 for Hlawka350.advB0Span2p14
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:51:22.179253+00:00
-- url     : https://prove2.me/submissions/f36aa9fa-0c98-4aaa-a221-257f90d08712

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
private def cap_adv350B0Span2_24_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(890377/100000000:ℚ),(890377/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_24_0_valid : cap_adv350B0Span2_24_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_24_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(78125000001/10000000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(78125000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_24_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9799572685057/10000000000000:ℚ),(44273/5000000:ℚ),(890747/10000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_24_1_valid : cap_adv350B0Span2_24_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_24_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(78125000001/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(78125000001/10000000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_24_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1224946585231/1250000000000:ℚ),(890747/10000000:ℚ),(4872883/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_24_2_valid : cap_adv350B0Span2_24_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_24_2) (p:=(7/2:ℚ)) (caps:=![⟨(78125000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_24_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_24_3_valid : cap_adv350B0Span2_24_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_24_3) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_24_4 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9799572685057/10000000000000:ℚ),(890747/10000000:ℚ),(44273/5000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_24_4_valid : cap_adv350B0Span2_24_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_24_4) (p:=(7/2:ℚ)) (caps:=![⟨(78125000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(78125000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(78125000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_24_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(890377/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_24_5_valid : cap_adv350B0Span2_24_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_24_5) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(78125000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(78125000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_24_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1224946585231/1250000000000:ℚ),(4872883/100000000:ℚ),(890747/10000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_24_6_valid : cap_adv350B0Span2_24_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_24_6) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(78125000001/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(78125000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_24_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_24_7_valid : cap_adv350B0Span2_24_7.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_24_7) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_24_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(10483721/50000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_24_8_valid : cap_adv350B0Span2_24_8.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_24_8) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_24_9 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_24_9_valid : cap_adv350B0Span2_24_9.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_24_9) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_24_10 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_24_10_valid : cap_adv350B0Span2_24_10.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_24_10) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_24_11 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_24_11_valid : cap_adv350B0Span2_24_11.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_24_11) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_24_12 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_24_12_valid : cap_adv350B0Span2_24_12.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_24_12) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B0Span2_24 : ChartReplay 64 122 13 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 123046091929755110730833360150674900950728475859104361359645941912755178126084740503932468439890878877354645688159085608455438513553948299469694762272391192465135138261734764753635787471157962008063725481252154747009513793917673470135441153079350773144363138317577352573430901708275745959866090920821946966582411434823485866876851432352676330530773849968981014860885991102103560240938211431344144813506717244611985773691230313662436820071051712642608811851202356622951771924780472176239139479574714416741723586461262888029154298435830537850142275586469175902606376128433885138166392488333647124038385981175088533597599611259294722002842350961423884732851903540952021209521235979879404352695554665366225097770271756294140997886529250248095146417511899117116966366424126800197601604517774244792699971084684549976971283109263105559137816585465213717594769988508939949035382792322212563400988090588024181943797277106188180816589350871338636633521582349375187475295778782156494267572599654090006714581174355153332934187940363767162622386998551358806687924231672222127300665989027495790798081967781858134065079999366895023193354586409689671207787341715885663272370166011869130654349811620457784075635387891656119517103128942310256134501257587728680793605406183703866546563829988951597303183780895826987289469895333728237350319783416215108906347803114134346122412303994434835481876406776535850295683055471012391565578562915927139022649737220161656122761452188714298584360152766887376870555382007830221284213185375622969067283314860927650657694442868474498955753878445815083620727967421197039504470841438069180137194155853304794676600426605880717265098939297980950909528482693474576173940109216659150753416323819796941918493407832816964529138128590506791407949765751180456967598680380863534142391568344399246289012313027962383071151549629607634717354136538132825610335518058363871227751218450980610488659017744404967861496716857379754699415134070427167786917741682791071950873076174436614642244136792442979876979280629905902148970827466255278887687173233684004540044351102860929514477875703282536508783523960943158120990087429643336753417714849369642001499314313552357004155370760632857603111386435445788877743271881709328569983917319652244859800155836386563348081037490600445189227165545022774394951969782147115469755108868260562704376972623086463022356132532044683315282286233470179856381625439610419684654781606734149902395302901310390469180980705475000337867323886488068200867582362803086181993964001903401817214971367500564667250467355447937224442154817091382157002229938676217415145422812386730158999444681845193700882095361225332698136550414334982892706438695400809938043695562977616359055435517659964641878455480618503729122207059685904973442816699229680330435592200001374447891610669282826516278622442229954986165470889840184597860444584530997618257891959740510200470952150720862289145193696135724703596948872893177714432129243690410276663044437088603928224316143535313609235132311407841055287158580320038192745542416031485844070628926919973670162191158692981833938588727995674140841888442043728317300200067015677583253903333895337769402027161998634573965583 j.val
  caps := ![cap_adv350B0Span2_24_0,cap_adv350B0Span2_24_1,cap_adv350B0Span2_24_2,cap_adv350B0Span2_24_3,cap_adv350B0Span2_24_4,cap_adv350B0Span2_24_5,cap_adv350B0Span2_24_6,cap_adv350B0Span2_24_7,cap_adv350B0Span2_24_8,cap_adv350B0Span2_24_9,cap_adv350B0Span2_24_10,cap_adv350B0Span2_24_11,cap_adv350B0Span2_24_12]
  extra := asRow 0 0

private def leaf_adv350B0Span2_24_0 : ReplayLeaf 122 13 := (decodeReplayLeaf 16 4028131214242257262236099627276974074530209429939808594495800326771267443496574175218880175239416682764891781436108140493712521808733539768094254284339910062879159999630434078542888739426097043733084450376131253382636635771815580717215938698293378 (-289966833901175661/62500000000000000:ℚ) true)
private def leaf_adv350B0Span2_24_1 : ReplayLeaf 122 13 := (decodeReplayLeaf 16 3922350953297100433186749008732043863905591134809515088525686863732486130250546429302681615205435120871707339896712730566759763099722502206714627968885311644880503007626034017859732772771607359908788846121234819461293361341299070135832793931710594 (-1129408767195717543/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_24_2 : ReplayLeaf 122 13 := (decodeReplayLeaf 16 3939938336255517550062635096432921265285921988279967258698726946453997026493050560475882929428631119117472123228738382575552844379752029273498394423013390850861440975548075105293000211114179590583167993201472123787372529881278251801298405250105472 (-567236462073752553/125000000000000000:ℚ) true)
private def leaf_adv350B0Span2_24_3 : ReplayLeaf 122 13 := (decodeReplayLeaf 16 3990179037985609381368537552413398519715769863234784149765308410493403148579719442381143753648394426141174139471051940509925471843139863349003737103040171600332094332057762185298176158997297158120856692031986840968021383863283912500289834751660291 (-2297878635436447189311/500000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_24_4 : ReplayLeaf 122 13 := (decodeReplayLeaf 16 4011475347690728084169775274911972627402695326329632844034654784033689199418736130037158725806586886849130759209734859575414359031106496242894139806255470101982001291923587202855111528820499311890681853551138852995821400543348478838199511942647938 (-577535705572691373/125000000000000000:ℚ) true)
private def leaf_adv350B0Span2_24_5 : ReplayLeaf 122 13 := (decodeReplayLeaf 16 4002209933260789761243742888424203974838077853192756394363113693041468938029793770721911695843098948519655987258825210297699230516258812153937636274677586310447198729229549536933342878066961756531630625388980349425726252126039152188288084934230275 (-23048070334366017/5000000000000000:ℚ) true)
private def leaf_adv350B0Span2_24_6 : ReplayLeaf 122 13 := (decodeReplayLeaf 16 4009878514515641544314922730568895178404563168460311398841876749788021030576450283817369708223629570427740587270058462319713646486568888421112762168333905268908928048788478787457147864606626340302873553448720109173339108697856778196596442910523651 (-1154611611324090429/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_24_7 : ReplayLeaf 122 13 := (decodeReplayLeaf 16 3839863759816533270607115096329301145331442479197820365363079995331134460468667774883855873167573145116903203042502976357194761765810504055456313872104895273643199855733961693113366093595534386250124275956931237448909114891936767334293963023257730 (-276414316143907773/62500000000000000:ℚ) true)
private def leaf_adv350B0Span2_24_8 : ReplayLeaf 122 13 := (decodeReplayLeaf 16 3938231585030014010126788819976978010343445151711829595233206795967627469874318881967791489472732411129217099327832499364986609682610638206948856424407679145667860332409369349001275795359861912848519563699220446067188518634636977370026934594834560 (-1133981469440484837/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_24_9 : ReplayLeaf 122 13 := (decodeReplayLeaf 16 3882340053631232410318763372946224505621802152710333409697220817465740556503302610014946360713819210765199643883677063901408149607048095810874506979958052504839745044842883617277757524663197886823681022087580178717886791048713047488532131628384390 (-2235775939486846497/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_24_10 : ReplayLeaf 122 13 := (decodeReplayLeaf 16 4008340104607636687500710699619667130217421920168320243832941198760336113953804516704433772491383644911725394470457618584178350784166675099748263891161367248339328699841323842031526424317320880244345847170433819816708379405006320726870372991992329 (-46166746501590381/10000000000000000:ℚ) true)
private def leaf_adv350B0Span2_24_11 : ReplayLeaf 122 13 := (decodeReplayLeaf 16 3999114333607257067848339480512676495315223299970772145891479869044394192942913978815633512503320801884025511685923394469140592365667866255871238284736337348093545791115838234913837758392385537527300527509106027240088623609018756251140459582292490 (-2303024336429710263/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_24_12 : ReplayLeaf 122 13 := (decodeReplayLeaf 16 3891564444144249122414352214575202629215600875277929138668980992421898557600988858759710619351601774055793294571296607454249627188615379570558881509862806572329867719997615850310087674511990162955305238275818122227003286307686763557434300365373963 (-44852882987372949/10000000000000000:ℚ) true)
private def leaf_adv350B0Span2_24_13 : ReplayLeaf 122 13 := (decodeReplayLeaf 16 3826379133207259576374791792452505384073575921358139041539828957813238881758408868961381878718523303353869088036132065410642723522516658433414953743426709950799073045001820392461502628691139387199338531375660009242128436456948800500644117067432459 (-112042526745669591/25000000000000000:ℚ) true)
private def leaf_adv350B0Span2_24_14 : ReplayLeaf 122 13 := (decodeReplayLeaf 16 3978792205182624238010430168529821369330997577910071610268332541306123978790468846570977597339844070491829756631140399597635436448653688099914092180718411093322803264361498922745913299602261028161427113919097353256333237059209559953778798273409158 (-1145660579696958321/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_24_15 : ReplayLeaf 122 13 := (decodeReplayLeaf 16 3850950349641519789839789980339296677608055266003557495129968033683226482946298158614580308396183503603954347766144342134626561147602671457647717712619031389222446662971458588297840237385618560028895677931350683252750430594360400710076256135168133 (-44353982700207531/10000000000000000:ℚ) true)
private def leaf_adv350B0Span2_24_16 : ReplayLeaf 122 13 := (decodeReplayLeaf 16 3982429268445652104541531922610228356075169036664757792026776524114649260949514008797491816533078954124197122310809509482954670738622708624382620269143543677158609844675148455548149711627852142257494458055350187430156172706359982652904698725630467 (-28790613371406120543/6250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_24_17 : ReplayLeaf 122 13 := (decodeReplayLeaf 16 3107887841115010764279465571963209008656468769490499206906343033394086689465504046882434378872062840978620055527584038304509161509350257335183678796180013980832693304473097247429801691308339643129795821039934642691871304132942581305519345489645702 (-285999947114102343/62500000000000000:ℚ) true)
private def leaf_adv350B0Span2_24_18 : ReplayLeaf 122 13 := (decodeReplayLeaf 16 3859987150154748690693777116284829478348270258174890675585564851195402502765899026564056087899503783915028653410019402664221316441105284956626897007391887968304791573788986706137438911384412825770656499707116764518961966795805511869705016584716556 (-555725805830075913/125000000000000000:ℚ) true)
private def leaf_adv350B0Span2_24_19 : ReplayLeaf 122 13 := (decodeReplayLeaf 16 3311596229025049389992339975999027968199521032134295737074987947220723220705595406709260323543623758422044857508172497904074932268120556592785183086993279528988026282017918171833221632851417455560236969212000090469595791113851032244517744132911372 (-1141369310193214841583/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_24_20 : ReplayLeaf 122 13 := (decodeReplayLeaf 16 3115055071034690041226866797072693553810169420627477913229914686509255130840585973950058846586548222258159115227397332169593759996856225616175921982649324631004739476779953756672564049794423429447029392065575269162988058860671391365596632663134340 (-2289016790054325433173/500000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_24_21 : ReplayLeaf 122 13 := (decodeReplayLeaf 16 2175020536178959465889826530460093168550879095572709140242295800006515614975933534848703925438472255559890344030928273339509104350831121909944047074608046598378301049414570192212858265607302972880335325724111816863567049979854593943379658786570763 (-1154317821221357678337/250000000000000000000:ℚ) true)

private def tree_adv350B0Span2_24 : ChartTree 122 13 :=
  .split 2 false
    (.split 1 false
      (.split 2 true
        (.split 1 true
          (.split 0 false
            (.split 0 true
              (.split 2 true
                (.split 1 true
                  (.split 2 false
                    (.split 1 false
                      (.split 0 false
                        (.split 0 true
                          (.leaf leaf_adv350B0Span2_24_0)
                          (.leaf leaf_adv350B0Span2_24_1))
                        (.leaf leaf_adv350B0Span2_24_2))
                      (.leaf leaf_adv350B0Span2_24_3))
                    (.leaf leaf_adv350B0Span2_24_4))
                  (.leaf leaf_adv350B0Span2_24_5))
                (.leaf leaf_adv350B0Span2_24_6))
              (.leaf leaf_adv350B0Span2_24_7))
            (.leaf leaf_adv350B0Span2_24_8))
          (.leaf leaf_adv350B0Span2_24_9))
        (.leaf leaf_adv350B0Span2_24_10))
      (.split 1 true
        (.leaf leaf_adv350B0Span2_24_11)
        (.split 2 true
          (.leaf leaf_adv350B0Span2_24_12)
          (.leaf leaf_adv350B0Span2_24_13))))
    (.split 1 false
      (.split 2 true
        (.split 1 true
          (.leaf leaf_adv350B0Span2_24_14)
          (.leaf leaf_adv350B0Span2_24_15))
        (.split 1 true
          (.leaf leaf_adv350B0Span2_24_16)
          (.leaf leaf_adv350B0Span2_24_17)))
      (.split 2 true
        (.split 1 true
          (.leaf leaf_adv350B0Span2_24_18)
          (.leaf leaf_adv350B0Span2_24_19))
        (.split 1 true
          (.leaf leaf_adv350B0Span2_24_20)
          (.leaf leaf_adv350B0Span2_24_21))))

private theorem support_adv350B0Span2_24 : ∀ j, ((model_adv350B0Span2_24.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_24_0_valid : leaf_adv350B0Span2_24_0.Valid model_adv350B0Span2_24 (((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_24) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false) leaf_adv350B0Span2_24_0 (by decide +kernel)
private theorem leaf_adv350B0Span2_24_1_valid : leaf_adv350B0Span2_24_1.Valid model_adv350B0Span2_24 (((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_24) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true true) leaf_adv350B0Span2_24_1 (by decide +kernel)
private theorem leaf_adv350B0Span2_24_2_valid : leaf_adv350B0Span2_24_2.Valid model_adv350B0Span2_24 ((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_24) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_adv350B0Span2_24_2 (by decide +kernel)
private theorem leaf_adv350B0Span2_24_3_valid : leaf_adv350B0Span2_24_3.Valid model_adv350B0Span2_24 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_24) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B0Span2_24_3 (by decide +kernel)
private theorem leaf_adv350B0Span2_24_4_valid : leaf_adv350B0Span2_24_4.Valid model_adv350B0Span2_24 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_24) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv350B0Span2_24_4 (by decide +kernel)
private theorem leaf_adv350B0Span2_24_5_valid : leaf_adv350B0Span2_24_5.Valid model_adv350B0Span2_24 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_24) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_adv350B0Span2_24_5 (by decide +kernel)
private theorem leaf_adv350B0Span2_24_6_valid : leaf_adv350B0Span2_24_6.Valid model_adv350B0Span2_24 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_24) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true true) leaf_adv350B0Span2_24_6 (by decide +kernel)
private theorem leaf_adv350B0Span2_24_7_valid : leaf_adv350B0Span2_24_7.Valid model_adv350B0Span2_24 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_24) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true) leaf_adv350B0Span2_24_7 (by decide +kernel)
private theorem leaf_adv350B0Span2_24_8_valid : leaf_adv350B0Span2_24_8.Valid model_adv350B0Span2_24 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_24) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true) leaf_adv350B0Span2_24_8 (by decide +kernel)
private theorem leaf_adv350B0Span2_24_9_valid : leaf_adv350B0Span2_24_9.Valid model_adv350B0Span2_24 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_24) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_adv350B0Span2_24_9 (by decide +kernel)
private theorem leaf_adv350B0Span2_24_10_valid : leaf_adv350B0Span2_24_10.Valid model_adv350B0Span2_24 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_24) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_adv350B0Span2_24_10 (by decide +kernel)
private theorem leaf_adv350B0Span2_24_11_valid : leaf_adv350B0Span2_24_11.Valid model_adv350B0Span2_24 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_24) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) leaf_adv350B0Span2_24_11 (by decide +kernel)
private theorem leaf_adv350B0Span2_24_12_valid : leaf_adv350B0Span2_24_12.Valid model_adv350B0Span2_24 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_24) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) leaf_adv350B0Span2_24_12 (by decide +kernel)
private theorem leaf_adv350B0Span2_24_13_valid : leaf_adv350B0Span2_24_13.Valid model_adv350B0Span2_24 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_24) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_adv350B0Span2_24_13 (by decide +kernel)
private theorem leaf_adv350B0Span2_24_14_valid : leaf_adv350B0Span2_24_14.Valid model_adv350B0Span2_24 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_24) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 1 true false) leaf_adv350B0Span2_24_14 (by decide +kernel)
private theorem leaf_adv350B0Span2_24_15_valid : leaf_adv350B0Span2_24_15.Valid model_adv350B0Span2_24 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_24) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_adv350B0Span2_24_15 (by decide +kernel)
private theorem leaf_adv350B0Span2_24_16_valid : leaf_adv350B0Span2_24_16.Valid model_adv350B0Span2_24 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_24) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false) leaf_adv350B0Span2_24_16 (by decide +kernel)
private theorem leaf_adv350B0Span2_24_17_valid : leaf_adv350B0Span2_24_17.Valid model_adv350B0Span2_24 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_24) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) leaf_adv350B0Span2_24_17 (by decide +kernel)
private theorem leaf_adv350B0Span2_24_18_valid : leaf_adv350B0Span2_24_18.Valid model_adv350B0Span2_24 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_24) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false) leaf_adv350B0Span2_24_18 (by decide +kernel)
private theorem leaf_adv350B0Span2_24_19_valid : leaf_adv350B0Span2_24_19.Valid model_adv350B0Span2_24 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_24) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true) leaf_adv350B0Span2_24_19 (by decide +kernel)
private theorem leaf_adv350B0Span2_24_20_valid : leaf_adv350B0Span2_24_20.Valid model_adv350B0Span2_24 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_24) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false) leaf_adv350B0Span2_24_20 (by decide +kernel)
private theorem leaf_adv350B0Span2_24_21_valid : leaf_adv350B0Span2_24_21.Valid model_adv350B0Span2_24 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_24) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true) leaf_adv350B0Span2_24_21 (by decide +kernel)

private theorem valid_adv350B0Span2_24 : tree_adv350B0Span2_24.Valid model_adv350B0Span2_24 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B0Span2_24_0_valid,leaf_adv350B0Span2_24_1_valid⟩,leaf_adv350B0Span2_24_2_valid⟩,leaf_adv350B0Span2_24_3_valid⟩,leaf_adv350B0Span2_24_4_valid⟩,leaf_adv350B0Span2_24_5_valid⟩,leaf_adv350B0Span2_24_6_valid⟩,leaf_adv350B0Span2_24_7_valid⟩,leaf_adv350B0Span2_24_8_valid⟩,leaf_adv350B0Span2_24_9_valid⟩,leaf_adv350B0Span2_24_10_valid⟩,⟨leaf_adv350B0Span2_24_11_valid,⟨leaf_adv350B0Span2_24_12_valid,leaf_adv350B0Span2_24_13_valid⟩⟩⟩,⟨⟨⟨leaf_adv350B0Span2_24_14_valid,leaf_adv350B0Span2_24_15_valid⟩,⟨leaf_adv350B0Span2_24_16_valid,leaf_adv350B0Span2_24_17_valid⟩⟩,⟨⟨leaf_adv350B0Span2_24_18_valid,leaf_adv350B0Span2_24_19_valid⟩,⟨leaf_adv350B0Span2_24_20_valid,leaf_adv350B0Span2_24_21_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B0Span2_24 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_24.orders model_adv350B0Span2_24.signs := by
    simpa only [model_adv350B0Span2_24,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_24.orders model_adv350B0Span2_24.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_24.orders model_adv350B0Span2_24.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_24.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B0Span2_24_0_valid
    · exact cap_adv350B0Span2_24_1_valid
    · exact cap_adv350B0Span2_24_2_valid
    · exact cap_adv350B0Span2_24_3_valid
    · exact cap_adv350B0Span2_24_4_valid
    · exact cap_adv350B0Span2_24_5_valid
    · exact cap_adv350B0Span2_24_6_valid
    · exact cap_adv350B0Span2_24_7_valid
    · exact cap_adv350B0Span2_24_8_valid
    · exact cap_adv350B0Span2_24_9_valid
    · exact cap_adv350B0Span2_24_10_valid
    · exact cap_adv350B0Span2_24_11_valid
    · exact cap_adv350B0Span2_24_12_valid
  have hExtra : model_adv350B0Span2_24.extra.eval (chartPoint p X)≤model_adv350B0Span2_24.extra.bound := by
    simp only [model_adv350B0Span2_24,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_24.signs i (model_adv350B0Span2_24.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_24 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_24,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_24 valid_adv350B0Span2_24
private def cap_adv350B0Span2_25_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(890377/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_25_1_valid : cap_adv350B0Span2_25_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_25_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_25_11 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_25_11_valid : cap_adv350B0Span2_25_11.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_25_11) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B0Span2_25 : ChartReplay 64 54 12 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 599923418318862724806622260057003115539509016834791294362166775852793928313936846474681835146814562908660119220041279531211550882281142738022010370243016195391252954276796744710800664116577038271880824433896400669859499477434083199469351169488040157737982540298436548276010539174085048238988910592401725900338751720201689412883331263705984372385198089593018739937848459195409723612364284917686111921398126088390829625840647671493682033426762522842938507253277659965804787115402729068373735238561962677742882391018741030201857967054044630487520977003025993106052422255963932409059765528864634336774651546566401662049506479564547709550005865254882460206825237636737976285945732656042306262939171004409002289280490280676152021978427956906739018729195556820310433803693002161764548682164289867077478482011593191373038022230205305143297456962042384360777289756232938237233488984058605541110967375915337199429810490645367456852260611250371647747812583345057423748547933655998648635599366548838191448197423120858486224021041272370422049972459292737452666772143924953381308638530097530973524905581471801693543560956682409816456415631315063060265775666014261524471390370316945509846288111923245385911013002773243089316287694812016783066226316612449336329567493771446155869642460182949363229071902081980851196433266521824934641797015769618533083278498776633426253335219057836731299210631591512340350915833769 j.val
  caps := ![cap_adv350B0Span2_24_3,cap_adv350B0Span2_25_1,cap_adv350B0Span2_24_0,cap_adv350B0Span2_24_4,cap_adv350B0Span2_24_6,cap_adv350B0Span2_24_2,cap_adv350B0Span2_24_7,cap_adv350B0Span2_24_8,cap_adv350B0Span2_24_12,cap_adv350B0Span2_24_9,cap_adv350B0Span2_24_10,cap_adv350B0Span2_25_11]
  extra := asRow 0 0

private def leaf_adv350B0Span2_25_0 : ReplayLeaf 54 12 := (decodeReplayLeaf 16 4028249050559813293393939564584925762027927860833507224552950612247460074921748974675333393286651626634307827392717973664291986983268491862077452011262155567807796449854534299574795370891062079375006341360085836137198644133494289146567548743782530 (-2319802542030429231/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_25_1 : ReplayLeaf 54 12 := (decodeReplayLeaf 16 4004788266904078457570982339253394110344361070355828005898265382412768300915099042391206745269098215918113452299334855993511087296897862910706935520871881856035829077805879773358685893788916139975182873588497548170320186905253766609779710828699778 (-92251674019222953/20000000000000000:ℚ) true)
private def leaf_adv350B0Span2_25_2 : ReplayLeaf 54 12 := (decodeReplayLeaf 16 3886519960991119390790214704774595325333426017811820176252329844334736759691425278815139243854554847368846512896251530169435492379337382671500748194647870155224728484897538750769683406758126632746295107948868580936758995088239859490240185201655938 (-1119091547762033979/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_25_3 : ReplayLeaf 54 12 := (decodeReplayLeaf 16 3999377746224287452391908529924766539030786504005278865089625905896345543315559325050307221668117578658714318205917206614813934085321600499660882495160010803700320567275656141402983677431083828692488423193670700513254586616417276024272456716042370 (-46063520328860259/10000000000000000:ℚ) true)
private def leaf_adv350B0Span2_25_4 : ReplayLeaf 54 12 := (decodeReplayLeaf 16 3743029890485790978374036157137862792562446140832355753703249909958903627044117370622490770153186465023294196826753087866123930960165006481770921702179604153080766109763527443695468206410277953662110505308491071785599454590236070520538788968947842 (-1077774754501253133/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_25_5 : ReplayLeaf 54 12 := (decodeReplayLeaf 16 3834958210995375060095972219125984351600138130527728170697574524238234310436248347646698378065691112214430827435650461339964105837247020250701438119381898143280092318618373390402293105170229157930242811068699893748600482314148560755190862072582272 (-276061189838250153/62500000000000000:ℚ) true)
private def leaf_adv350B0Span2_25_6 : ReplayLeaf 54 12 := (decodeReplayLeaf 16 3793317789255540883847453649949679318350051288210615411013385102083555363295378969552567401664916692772548645758673635375291010732897495608530473188191599960667610613320566290227183402291242548065576869918815936350265437227145423649264252789829766 (-2184509510193355179/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_25_7 : ReplayLeaf 54 12 := (decodeReplayLeaf 16 3989334778798840848748975902299423889213793480998781774994758135289795303284939613803716294036165039126209064927603470166663208159338053839960955830719826971703572399982312744253890043460810008345733613449477702709301718111316002172631221711851784 (-2297392410883223307399/500000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_25_8 : ReplayLeaf 54 12 := (decodeReplayLeaf 16 3854293447237010930540673829793484647107933178824674983169013169651108019116024493903638651937584704821588690973160463401969069746114745326280572982534703731395350167623063662815017887861034454965699194015082151367588190658629603722452854948601986 (-554906097382186269/125000000000000000:ℚ) true)
private def leaf_adv350B0Span2_25_9 : ReplayLeaf 54 12 := (decodeReplayLeaf 16 4025775842331568558565394523378396359502408150483124045077970512775556163697879874080011218019928703630531092068957245907960755227090357953524387353058156008033852623931134028238457233986790357550201535336425820702482398176423790816131634731188354 (-2318378248152556185789/500000000000000000000:ℚ) true)

private def tree_adv350B0Span2_25 : ChartTree 54 12 :=
  .split 1 false
    (.split 2 true
      (.split 2 false
        (.split 1 true
          (.split 0 false
            (.split 0 true
              (.split 1 false
                (.split 2 true
                  (.split 2 false
                    (.leaf leaf_adv350B0Span2_25_0)
                    (.leaf leaf_adv350B0Span2_25_1))
                  (.leaf leaf_adv350B0Span2_25_2))
                (.leaf leaf_adv350B0Span2_25_3))
              (.leaf leaf_adv350B0Span2_25_4))
            (.leaf leaf_adv350B0Span2_25_5))
          (.leaf leaf_adv350B0Span2_25_6))
        (.leaf leaf_adv350B0Span2_25_7))
      (.leaf leaf_adv350B0Span2_25_8))
    (.leaf leaf_adv350B0Span2_25_9)

private theorem support_adv350B0Span2_25 : ∀ j, ((model_adv350B0Span2_25.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_25_0_valid : leaf_adv350B0Span2_25_0.Valid model_adv350B0Span2_25 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_25) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false) leaf_adv350B0Span2_25_0 (by decide +kernel)
private theorem leaf_adv350B0Span2_25_1_valid : leaf_adv350B0Span2_25_1.Valid model_adv350B0Span2_25 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_25) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_adv350B0Span2_25_1 (by decide +kernel)
private theorem leaf_adv350B0Span2_25_2_valid : leaf_adv350B0Span2_25_2.Valid model_adv350B0Span2_25 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_25) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) leaf_adv350B0Span2_25_2 (by decide +kernel)
private theorem leaf_adv350B0Span2_25_3_valid : leaf_adv350B0Span2_25_3.Valid model_adv350B0Span2_25 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_25) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true) leaf_adv350B0Span2_25_3 (by decide +kernel)
private theorem leaf_adv350B0Span2_25_4_valid : leaf_adv350B0Span2_25_4.Valid model_adv350B0Span2_25 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_25) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 0 true true) leaf_adv350B0Span2_25_4 (by decide +kernel)
private theorem leaf_adv350B0Span2_25_5_valid : leaf_adv350B0Span2_25_5.Valid model_adv350B0Span2_25 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_25) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_adv350B0Span2_25_5 (by decide +kernel)
private theorem leaf_adv350B0Span2_25_6_valid : leaf_adv350B0Span2_25_6.Valid model_adv350B0Span2_25 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_25) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true true) leaf_adv350B0Span2_25_6 (by decide +kernel)
private theorem leaf_adv350B0Span2_25_7_valid : leaf_adv350B0Span2_25_7.Valid model_adv350B0Span2_25 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_25) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_adv350B0Span2_25_7 (by decide +kernel)
private theorem leaf_adv350B0Span2_25_8_valid : leaf_adv350B0Span2_25_8.Valid model_adv350B0Span2_25 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_25) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true) leaf_adv350B0Span2_25_8 (by decide +kernel)
private theorem leaf_adv350B0Span2_25_9_valid : leaf_adv350B0Span2_25_9.Valid model_adv350B0Span2_25 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_25) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_adv350B0Span2_25_9 (by decide +kernel)

private theorem valid_adv350B0Span2_25 : tree_adv350B0Span2_25.Valid model_adv350B0Span2_25 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B0Span2_25_0_valid,leaf_adv350B0Span2_25_1_valid⟩,leaf_adv350B0Span2_25_2_valid⟩,leaf_adv350B0Span2_25_3_valid⟩,leaf_adv350B0Span2_25_4_valid⟩,leaf_adv350B0Span2_25_5_valid⟩,leaf_adv350B0Span2_25_6_valid⟩,leaf_adv350B0Span2_25_7_valid⟩,leaf_adv350B0Span2_25_8_valid⟩,leaf_adv350B0Span2_25_9_valid⟩

theorem middlePrimal_replay_adv350B0Span2_25 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_25.orders model_adv350B0Span2_25.signs := by
    simpa only [model_adv350B0Span2_25,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_25.orders model_adv350B0Span2_25.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_25.orders model_adv350B0Span2_25.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_25.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B0Span2_24_3_valid
    · exact cap_adv350B0Span2_25_1_valid
    · exact cap_adv350B0Span2_24_0_valid
    · exact cap_adv350B0Span2_24_4_valid
    · exact cap_adv350B0Span2_24_6_valid
    · exact cap_adv350B0Span2_24_2_valid
    · exact cap_adv350B0Span2_24_7_valid
    · exact cap_adv350B0Span2_24_8_valid
    · exact cap_adv350B0Span2_24_12_valid
    · exact cap_adv350B0Span2_24_9_valid
    · exact cap_adv350B0Span2_24_10_valid
    · exact cap_adv350B0Span2_25_11_valid
  have hExtra : model_adv350B0Span2_25.extra.eval (chartPoint p X)≤model_adv350B0Span2_25.extra.bound := by
    simp only [model_adv350B0Span2_25,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_25.signs i (model_adv350B0Span2_25.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_25 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_25,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_25 valid_adv350B0Span2_25
private def cap_adv350B0Span2_26_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_26_4_valid : cap_adv350B0Span2_26_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_26_4) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B0Span2_26 : ChartReplay 64 29 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 3257433566504248956511509535481580464162275104967353106560485083928218047746393845617695763759080470654496200011804774804652254676501559410021225035724041511818905285594801672980058537437718716224904425125475547195031265582949590532714250580660265382715920183586338071401158747948081796325610089287108252671773611083793549607820882368099722922200432631148060650548274134705731292071576927034430213647763731415350998579834131640885534723634961469094822187837651072500890688093988535335791995486615932892045847906139619906890796606320888724236253330602880645679346979778459860056891218037085387886371096671713542766893728587166720375959001077393866566812910244096593103842106381594851712195964910555646092720058097397796747988428285915310405138193258584 j.val
  caps := ![cap_adv350B0Span2_24_3,cap_adv350B0Span2_24_7,cap_adv350B0Span2_24_10,cap_adv350B0Span2_24_9,cap_adv350B0Span2_26_4,cap_adv350B0Span2_24_8,cap_adv350B0Span2_25_11]
  extra := asRow 0 0

private def leaf_adv350B0Span2_26_0 : ReplayLeaf 29 7 := (decodeReplayLeaf 16 4022483223689088181318929329031450021299958205518094172937906591965900194043786300734273083598406736099204391053236707233921156847476928638665602351083606452132550936455097800577863507079149787690333981343615763888550719260433060286127750402326658 (-2316482079704774361/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_26_1 : ReplayLeaf 29 7 := (decodeReplayLeaf 16 3760617455772726907212040223073971282335360453257644429358120376989313888341895675252438880409783017437665506175520539137244994844637814262513687693286680411749938991946419021952638310523926672352208326973598485286773381962079750647770886867529856 (-1082838937763230263/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_26_2 : ReplayLeaf 29 7 := (decodeReplayLeaf 16 3913532973054382233868227241220843094966881897468757691739510830017420453266441612028940954383033357179793108979578030702744243674700214670118202422733798704126499341236446939021360227972434459023133114616554139034825163002585802861323828623356032 (-11268697177275327/2500000000000000:ℚ) true)
private def leaf_adv350B0Span2_26_3 : ReplayLeaf 29 7 := (decodeReplayLeaf 16 3927385746991758131769357527912589032565111667011245085210707322105621844225448219828485831545079133947834750116258749316685382893525982355239105736626511738128819247998183129896381832681548738896481057200017917504229407171403249505151031308656768 (-1130858513361786099/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_26_4 : ReplayLeaf 29 7 := (decodeReplayLeaf 16 4002572011653881543413032347068330402262044327776322192104055900921283996654507515418215642586048787625951662035039480024503442935957868914053980843977870841741640603100923935351353431150950513120598034197583776268902163969091828995726077184729218 (-1152507761718319887/250000000000000000:ℚ) true)

private def tree_adv350B0Span2_26 : ChartTree 29 7 :=
  .split 1 true
    (.split 2 false
      (.split 1 false
        (.split 2 true
          (.leaf leaf_adv350B0Span2_26_0)
          (.leaf leaf_adv350B0Span2_26_1))
        (.leaf leaf_adv350B0Span2_26_2))
      (.leaf leaf_adv350B0Span2_26_3))
    (.leaf leaf_adv350B0Span2_26_4)

private theorem support_adv350B0Span2_26 : ∀ j, ((model_adv350B0Span2_26.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_26_0_valid : leaf_adv350B0Span2_26_0.Valid model_adv350B0Span2_26 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_26) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) leaf_adv350B0Span2_26_0 (by decide +kernel)
private theorem leaf_adv350B0Span2_26_1_valid : leaf_adv350B0Span2_26_1.Valid model_adv350B0Span2_26 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_26) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_adv350B0Span2_26_1 (by decide +kernel)
private theorem leaf_adv350B0Span2_26_2_valid : leaf_adv350B0Span2_26_2.Valid model_adv350B0Span2_26 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_26) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B0Span2_26_2 (by decide +kernel)
private theorem leaf_adv350B0Span2_26_3_valid : leaf_adv350B0Span2_26_3.Valid model_adv350B0Span2_26 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_26) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true) leaf_adv350B0Span2_26_3 (by decide +kernel)
private theorem leaf_adv350B0Span2_26_4_valid : leaf_adv350B0Span2_26_4.Valid model_adv350B0Span2_26 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_26) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B0Span2_26_4 (by decide +kernel)

private theorem valid_adv350B0Span2_26 : tree_adv350B0Span2_26.Valid model_adv350B0Span2_26 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B0Span2_26_0_valid,leaf_adv350B0Span2_26_1_valid⟩,leaf_adv350B0Span2_26_2_valid⟩,leaf_adv350B0Span2_26_3_valid⟩,leaf_adv350B0Span2_26_4_valid⟩

theorem middlePrimal_replay_adv350B0Span2_26 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_26.orders model_adv350B0Span2_26.signs := by
    simpa only [model_adv350B0Span2_26,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_26.orders model_adv350B0Span2_26.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_26.orders model_adv350B0Span2_26.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_26.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B0Span2_24_3_valid
    · exact cap_adv350B0Span2_24_7_valid
    · exact cap_adv350B0Span2_24_10_valid
    · exact cap_adv350B0Span2_24_9_valid
    · exact cap_adv350B0Span2_26_4_valid
    · exact cap_adv350B0Span2_24_8_valid
    · exact cap_adv350B0Span2_25_11_valid
  have hExtra : model_adv350B0Span2_26.extra.eval (chartPoint p X)≤model_adv350B0Span2_26.extra.bound := by
    simp only [model_adv350B0Span2_26,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_26.signs i (model_adv350B0Span2_26.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_26 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_26,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_26 valid_adv350B0Span2_26
private def model_adv350B0Span2_27 : ChartReplay 64 18 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 1388051229677786677418545046116853551554709870401232497901008109562893610094685136042529156418833549554988627848571555937832957256771091529963924467611818622661742922464196364663594705187468295754302629495114970266902407091121588201632677093972988372950451810209494674509312112513983623201347281288192063382340777845780892785005705033957384830625470926862776046120071434491595180436825965486005713049740922918488156099093893254646028851359167526168309123812527173547 j.val
  caps := ![cap_adv350B0Span2_24_12,cap_adv350B0Span2_24_3,cap_adv350B0Span2_24_10,cap_adv350B0Span2_25_11]
  extra := asRow 0 0

private def leaf_adv350B0Span2_27_0 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 4120250510852709044627510481041556143437542976135955087346081180361574944557530285507995070228450871919243577279136446753632419463421202049112446149886732263054086043651850465680908180273318202421927037164182413003218347195929268278447950700155010 (-1157793869558564667/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_27_1 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 3867954020867745541543964425738073759065426282062647461306918290197477786637873139407908860119594922391185399619864597288182043294386354083476221652185257052482913476930828334310160496714151932230777494682467280213939853968383691633417714083287168 (-556872807498582081/125000000000000000:ℚ) true)
private def leaf_adv350B0Span2_27_2 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 3723557985995213000975791322287122779691894869866905101553718417567854522219945966414941044703528834457003335211852182076746796642532688962847093287822067484738043879542354987696532280567683862773307599626993327986497466531852889701593552742555778 (-2144335927990059711/500000000000000000:ℚ) true)

private def tree_adv350B0Span2_27 : ChartTree 18 4 :=
  .split 1 true
    (.split 1 false
      (.leaf leaf_adv350B0Span2_27_0)
      (.leaf leaf_adv350B0Span2_27_1))
    (.leaf leaf_adv350B0Span2_27_2)

private theorem support_adv350B0Span2_27 : ∀ j, ((model_adv350B0Span2_27.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_27_0_valid : leaf_adv350B0Span2_27_0.Valid model_adv350B0Span2_27 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_27) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) leaf_adv350B0Span2_27_0 (by decide +kernel)
private theorem leaf_adv350B0Span2_27_1_valid : leaf_adv350B0Span2_27_1.Valid model_adv350B0Span2_27 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_27) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv350B0Span2_27_1 (by decide +kernel)
private theorem leaf_adv350B0Span2_27_2_valid : leaf_adv350B0Span2_27_2.Valid model_adv350B0Span2_27 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_27) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B0Span2_27_2 (by decide +kernel)

private theorem valid_adv350B0Span2_27 : tree_adv350B0Span2_27.Valid model_adv350B0Span2_27 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350B0Span2_27_0_valid,leaf_adv350B0Span2_27_1_valid⟩,leaf_adv350B0Span2_27_2_valid⟩

theorem middlePrimal_replay_adv350B0Span2_27 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_27.orders model_adv350B0Span2_27.signs := by
    simpa only [model_adv350B0Span2_27,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_27.orders model_adv350B0Span2_27.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_27.orders model_adv350B0Span2_27.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_27.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B0Span2_24_12_valid
    · exact cap_adv350B0Span2_24_3_valid
    · exact cap_adv350B0Span2_24_10_valid
    · exact cap_adv350B0Span2_25_11_valid
  have hExtra : model_adv350B0Span2_27.extra.eval (chartPoint p X)≤model_adv350B0Span2_27.extra.bound := by
    simp only [model_adv350B0Span2_27,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_27.signs i (model_adv350B0Span2_27.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_27 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_27,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_27 valid_adv350B0Span2_27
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
    let O : Fin 4 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]]]
    let S : Fin 4 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,true],![true,false,true]],![![true,true,true],![true,false,true],![false,false,true]],![![true,true,true],![true,false,true],![true,true,false]],![![true,true,true],![true,false,true],![false,true,false]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B0Span2_24 p ha hb X h
  · exact middlePrimal_replay_adv350B0Span2_25 p ha hb X h
  · exact middlePrimal_replay_adv350B0Span2_26 p ha hb X h
  · exact middlePrimal_replay_adv350B0Span2_27 p ha hb X h

#print axioms solution
