-- Prove2me | solution 1 for Hlawka330.advB2Span1p6
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:56:44.153445+00:00
-- url     : https://prove2.me/submissions/76c8ad77-67fa-4528-ab75-a48d23a92a3d

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B2Span1N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10221391790365, 10221391790368), (10444192637219, 10444192637222), (10668389954826, 10668389954829),
  (10893971456634, 10893971456637), (11120925143861, 11120925143864), (11349239294661, 11349239294664), (11578902453862, 11578902453865),
  (11809903423211, 11809903423214), (12042231252116, 12042231252119), (12275875228842, 12275875228845), (12510824872130, 12510824872133),
  (12747069923228, 12747069923231), (12984600338287, 12984600338290), (13223406281126, 13223406281129), (13463478116317, 13463478116320),
  (13704806402594, 13704806402597), (13947381886559, 13947381886562), (14191195496659, 14191195496662), (14436238337434, 14436238337437),
  (14682501684016, 14682501684019), (14929976976858, 14929976976861), (15178655816686, 15178655816689), (15428529959670, 15428529959673),
  (15679591312785, 15679591312788), (15931831929367, 15931831929370), (16185244004847, 16185244004850), (16439819872657, 16439819872660),
  (16695552000296, 16695552000299), (16952432985550, 16952432985553), (17210455552858, 17210455552861), (17469612549820, 17469612549823),
  (17729896943830, 17729896943833), (17991301818846, 17991301818849), (18253820372269, 18253820372272), (18517445911944, 18517445911947),
  (18782171853262, 18782171853265), (19047991716378, 19047991716381), (19314899123517, 19314899123520), (19582887796380, 19582887796383),
  (19851951553640, 19851951553643), (20122084308524, 20122084308527), (20393280066477, 20393280066480), (20665532922910, 20665532922913),
  (20938837061015, 20938837061018), (21213186749661, 21213186749664), (21488576341355, 21488576341358), (21765000270271, 21765000270274),
  (22042453050343, 22042453050346), (22320929273417, 22320929273420), (22600423607465, 22600423607468), (22880930794854, 22880930794857),
  (23162445650666, 23162445650669), (23444963061079, 23444963061082), (23728477981785, 23728477981788), (24012985436467, 24012985436470),
  (24298480515317, 24298480515320), (24584958373599, 24584958373602), (24872414230256, 24872414230259), (25160843366554, 25160843366557),
  (25450241124771, 25450241124774), (25740602906924, 25740602906927), (26031924173525, 26031924173528), (26324200442382, 26324200442385),
  (26617427287425, 26617427287428)
]

def supportGridAdverse375BLower330B2Span1N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower330B2Span1N64[i.val]!⟩

theorem supportGridValidAdverse375BLower330B2Span1N64 : supportGridAdverse375BLower330B2Span1N64.Valid (137/97:ℚ) (137/97:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (17/5 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (11306742163/50000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1552980119343/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (61306742163/50000000000 : ℝ) ^ (17/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(61306742163/50000000000:ℚ)) (y:=(2:ℚ)) (p:=(17/5:ℚ)) ⟨61306742163, 50000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13814328551943/10000000000000 : ℝ) ^ (17/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13814328551943/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(17/5:ℚ)) ⟨13814328551943, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (17/5 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(12359/10000:ℚ),(2150439/1000000:ℚ),(361943/500000:ℚ),(11306742163/50000000000:ℚ),(1552980119343/10000000000000:ℚ)⟩
private def cap_adv330B2Span1p6_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5395607/100000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_adv330B2Span1p6_0_0_valid : cap_adv330B2Span1p6_0_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span1p6_0_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span1p6_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(526231/50000000:ℚ),(526231/50000000:ℚ)⟩⟩

private theorem cap_adv330B2Span1p6_0_1_valid : cap_adv330B2Span1p6_0_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span1p6_0_1) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span1p6_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2445710686377/2500000000000:ℚ),(8367/800000:ℚ),(38042/390625:ℚ)⟩⟩

private theorem cap_adv330B2Span1p6_0_2_valid : cap_adv330B2Span1p6_0_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span1p6_0_2) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span1p6_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(526231/50000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_adv330B2Span1p6_0_3_valid : cap_adv330B2Span1p6_0_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span1p6_0_3) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span1p6_0_4 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2445710686377/2500000000000:ℚ),(38042/390625:ℚ),(8367/800000:ℚ)⟩⟩

private theorem cap_adv330B2Span1p6_0_4_valid : cap_adv330B2Span1p6_0_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span1p6_0_4) (p:=(17/5:ℚ)) (caps:=![⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span1p6_0_5 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9782842759453/10000000000000:ℚ),(38042/390625:ℚ),(1340793/25000000:ℚ)⟩⟩

private theorem cap_adv330B2Span1p6_0_5_valid : cap_adv330B2Span1p6_0_5.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span1p6_0_5) (p:=(17/5:ℚ)) (caps:=![⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span1p6_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5395607/100000000:ℚ),(526231/50000000:ℚ)⟩⟩

private theorem cap_adv330B2Span1p6_0_6_valid : cap_adv330B2Span1p6_0_6.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span1p6_0_6) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span1p6_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9782842759453/10000000000000:ℚ),(1340793/25000000:ℚ),(38042/390625:ℚ)⟩⟩

private theorem cap_adv330B2Span1p6_0_7_valid : cap_adv330B2Span1p6_0_7.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span1p6_0_7) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span1p6_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(1268841/25000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_adv330B2Span1p6_0_8_valid : cap_adv330B2Span1p6_0_8.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span1p6_0_8) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span1p6_0_9 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(19915681/50000000:ℚ),(863841/4000000:ℚ)⟩⟩

private theorem cap_adv330B2Span1p6_0_9_valid : cap_adv330B2Span1p6_0_9.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span1p6_0_9) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span1p6_0_10 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5395607/100000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_adv330B2Span1p6_0_10_valid : cap_adv330B2Span1p6_0_10.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span1p6_0_10) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span1p6_0_11 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(19915681/50000000:ℚ),(1268841/25000000:ℚ)⟩⟩

private theorem cap_adv330B2Span1p6_0_11_valid : cap_adv330B2Span1p6_0_11.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span1p6_0_11) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span1p6_0_12 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3355939925491/5000000000000:ℚ),(38116687/100000000:ℚ),(38116687/100000000:ℚ)⟩⟩

private theorem cap_adv330B2Span1p6_0_12_valid : cap_adv330B2Span1p6_0_12.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span1p6_0_12) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span1p6_0_13 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(863841/4000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_adv330B2Span1p6_0_13_valid : cap_adv330B2Span1p6_0_13.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span1p6_0_13) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B2Span1p6_0 : ChartReplay 64 122 14 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span1N64 (by decide) (137/97:ℚ) 70610774994034009438588454675578687866150559909677145319706662323445734536333646995918639949740736837640495023964153980190743516869161769875865496424929630532251175280202675552844210545969155379952844307030316649713323719704496212832408430468608976909565466534425484863646406877878177751828204959500356455930507639550800590489880976218301427066198255572542665519585311843144640897966704521150858642558122147918438584861087777810447523153535201116766057225783061549757766014763084171587498409772773354773861117086197953898959930397088098816511296233904410987816948265702084196610181401757047827311093653129363521465020748951324136426030216262381542188883232526754391284697483470270820171227778271136059069642767307206017608075898511758192014287737412523623910143990691329905971177586767341269428608777353204085695423391634438287940961709565182048547266518031679602561252331390376523940035106612228802380010238797499360517359252049625797693635031747710847359655940314152699166451707421561309102487624775519288562667621176384818003035553854559692372781442450685640656164786907811853996909654125218259879740134376497066133574675948219244013647469406572533681553208486042095976527210407188066697794922112196066129964267694945597205627806662349201252678479677052619689228925119574462588330550599831765101305430105711415844425904047602044440249872283506293226236019092637306362088110304827225753258737789184340989254052765184122268968863648435621062708210299818797652477411700227294873211483114657707127145127113196856522184624834608861284218849562390648285779106321561128960854103698030077797448158848504465911537887510646912298330318188936804898064736594131190137677554967419285151145107853623557765323172825025449195509488047398421341305943101678285775981283876190206104620995008172307539248203757194192344866752206175150242447788294715993815529579498041945143089031024413340766738129970026173074063035757947950962424849992891235414431639382528518802801347379919749648531477170492957994788347874863321942393464738501816811632235494071065383055883786087911599712800071878088305954793589296915973340067465513557754152044751839645537422935747569246825616960292602194983212492493473832882527085766401305840249003820136077733053246058884992974587212348882041974679555816379092190343550663798041575032441360127598531288129498815266199522514208196596659101406330552725842989245468466131404066934040497910381038488224987721321197723643421342034907160561744053503615249302356719278878458971859082566799719025361231433901018478325393930621578701989983521634311520740763974988536252149307296207398279098896638996710578106806846154141167167479068227796257784770953877437399830900173115878909809345321936262462419222076493113172807523011958404995338571736614905757039355494306436797304488907993094587718693951298970709111026212184370355949372457736306703604675590010029722827798398608253618532291679880795520188791190846184493895056698535694351284780033030571473900861336530549943755430090735779316882306052855139007674115284118305476773486741932488103212569217956319885722320592005972263210759921024380109627521962610872801369917305215025828728796889725352623403093536671983 j.val
  caps := ![cap_adv330B2Span1p6_0_0,cap_adv330B2Span1p6_0_1,cap_adv330B2Span1p6_0_2,cap_adv330B2Span1p6_0_3,cap_adv330B2Span1p6_0_4,cap_adv330B2Span1p6_0_5,cap_adv330B2Span1p6_0_6,cap_adv330B2Span1p6_0_7,cap_adv330B2Span1p6_0_8,cap_adv330B2Span1p6_0_9,cap_adv330B2Span1p6_0_10,cap_adv330B2Span1p6_0_11,cap_adv330B2Span1p6_0_12,cap_adv330B2Span1p6_0_13]
  extra := asRow 0 0

private def leaf_adv330B2Span1p6_0_0 : ReplayLeaf 122 14 := (decodeReplayLeaf 16 3830573548707922627678611938403988836481955382860621178932287888133288083202522299220294748741300720703834924370120614623334825106786877354197101315638856928019902675465714221983808462694106820538476571944145828246642761253469307992366749389881600 (-110298220827532839/25000000000000000:ℚ) true)
private def leaf_adv330B2Span1p6_0_1 : ReplayLeaf 122 14 := (decodeReplayLeaf 16 3791722232380091392707401978401082512552857502300264462440128606212828883199714004561524853638867695427448443385389196325490963690893429409044480705934297477661973270785382101366106016912329576013002136415976805148266653534861224137277284656820480 (-2183590610638925332281/500000000000000000000:ℚ) true)
private def leaf_adv330B2Span1p6_0_2 : ReplayLeaf 122 14 := (decodeReplayLeaf 16 3812800060424807599499804457800609968753860424428356443888288108946913574371618473029863140636785816236433437201082408352758112061834622285041562851371885133430293468600754901687780161304184118594851437423973641423334312648966923851124956707881216 (-219572897533320573/50000000000000000:ℚ) true)
private def leaf_adv330B2Span1p6_0_3 : ReplayLeaf 122 14 := (decodeReplayLeaf 16 3817012239932670977913215643896696451797192410840365654829895479604180205468757069387891218612667875075862224544895242736266577875609074820102439177870322435371692651863052775889904280484546862875138150875996455018711828720639934085025950695100546 (-219815470553101881/50000000000000000:ℚ) true)
private def leaf_adv330B2Span1p6_0_4 : ReplayLeaf 122 14 := (decodeReplayLeaf 16 3813384371236419912022397956582603489918143280260531873839639145273092626790132717284963933627484318801718598306019506700983868974317663463691732951339023429206631882230580787444465270200713110810343290076476658681203347850639504107482569474769152 (-219606550992504261/50000000000000000:ℚ) true)
private def leaf_adv330B2Span1p6_0_5 : ReplayLeaf 122 14 := (decodeReplayLeaf 16 3625141973958681248862899986089602451977170574043300300769638560399560220828836480531741979743507653979977408875047719218287061613068332552990924784756393174152342061708146493926277069897229648603022088303496617840063469665216735742662313311920258 (-208765980322016217/50000000000000000:ℚ) true)
private def leaf_adv330B2Span1p6_0_6 : ReplayLeaf 122 14 := (decodeReplayLeaf 16 3719123548021896061707335862362074021122442266048729018787250637068207691124248683192918972131927765544620916909116896903838850698889256660967073382816706892322374102498194708871675514414794941107805337552871599019047299527386914458485630497828992 (-53544556422045747/12500000000000000:ℚ) true)
private def leaf_adv330B2Span1p6_0_7 : ReplayLeaf 122 14 := (decodeReplayLeaf 16 3716660524143819637720383578687189429404015166472183666761665234222691185562049517463120318461412820166723606286182248504207987538782188858233162857755916515508748025994434649014499161001038979867790141717501728939025821336453913627464339173589126 (-214036381824889587/50000000000000000:ℚ) true)
private def leaf_adv330B2Span1p6_0_8 : ReplayLeaf 122 14 := (decodeReplayLeaf 16 3819428926319824901292712815815999900800154727491837602196740530557278299609554621733209394362669895256102624924814182276686810729405140613317210558301847740228316447625748602400355265459288072284327601035148266309295433739636142249764631925424650 (-21995464111523919/5000000000000000:ℚ) true)
private def leaf_adv330B2Span1p6_0_9 : ReplayLeaf 122 14 := (decodeReplayLeaf 16 3807099611351841847052201240810678458482788903325666889442276001493783516949323426750772925381973284357605537069035219685435111901736716990630516433730021470726509285358139954372736851499587679411195044094460307359332523745866036341568641802109451 (-43848924107510133/10000000000000000:ℚ) true)
private def leaf_adv330B2Span1p6_0_10 : ReplayLeaf 122 14 := (decodeReplayLeaf 16 3717673385117402102212844470556720538215198797389176957704052006504092426317515574815074040871340579953934599582518890913772890349424601046312873796981350951800326920821186609360079817517992015581905474987737808357003565884524955356339160074355212 (-214094709315013563/50000000000000000:ℚ) true)
private def leaf_adv330B2Span1p6_0_11 : ReplayLeaf 122 14 := (decodeReplayLeaf 16 3704814431846769789650604190559951259997023675740508642462650597560506083720384321395747490316365352688137467855584785636388017366718338217667879064870639513030638639785693828025737238162074909815572215945004556319741048838435018455732249706299916 (-8534167387743123/2000000000000000:ℚ) true)
private def leaf_adv330B2Span1p6_0_12 : ReplayLeaf 122 14 := (decodeReplayLeaf 16 3767996056540542144279835480989425075937191147664923279385287148412109324596042185491101456239007237713439888195600294003667921085822919986627142799051354709558990416649383238380275014372945165841224522828875254662238057002032863156345787485979136 (-108496355786701719/25000000000000000:ℚ) true)
private def leaf_adv330B2Span1p6_0_13 : ReplayLeaf 122 14 := (decodeReplayLeaf 16 3665471193172925312089842035015505647048147784077046935003994519187960988120817377267260915385406335551637129077799791891945904443675188526953425352113693056503814761153633159352999926910009153018900303847508089894251500533836155490581454229921925 (-6596514662585997/1562500000000000:ℚ) true)
private def leaf_adv330B2Span1p6_0_14 : ReplayLeaf 122 14 := (decodeReplayLeaf 16 3780119600750635220185103249850740833829257041494080122791095664629748768652818819726695402906429855221503928389400082207751842605498814102669091205433320273727522244065378877991700312019712322842617712740468105637243642020143329108853786796294656 (-2201012339298779079831/500000000000000000000:ℚ) true)
private def leaf_adv330B2Span1p6_0_15 : ReplayLeaf 122 14 := (decodeReplayLeaf 16 2875532907840310607083539610091028694243348408773748433759608084764338686828636394592490624354811888172998863355216936348166399201207127240368450237118438403425954044083552796547802193338841617738204450581561990003202770112560087077470101514072197 (-2192718535396016739741/500000000000000000000:ℚ) true)
private def leaf_adv330B2Span1p6_0_16 : ReplayLeaf 122 14 := (decodeReplayLeaf 16 3673468669030291446187142536926295297690094864042761991041652507803436498781250239331528375869684427129780614829119511696145357961813162866813155079423584978659858186500794284567547893814528712330500814983519947058468100243609810261305882339897479 (-2115490312637730066999/500000000000000000000:ℚ) true)
private def leaf_adv330B2Span1p6_0_17 : ReplayLeaf 122 14 := (decodeReplayLeaf 16 3158235152935234710755718557923656570409451775708293777261077205909371413244463639265928950845655713916105645835888336190274377868899278403743691780068866360969369830856475898626746895058914880484021011135599421427662502267834475469643806847266946 (-218629097859532521/50000000000000000:ℚ) true)
private def leaf_adv330B2Span1p6_0_18 : ReplayLeaf 122 14 := (decodeReplayLeaf 16 2859847784374323959372507235244437590071440788356601854489583073941798875175350881131753810042441833502610386418826694952218454510399188511411305381078741239444380603738600262510562165449703803990052163898854902060444402247157904106266474180968971 (-274298110136043556059/62500000000000000000:ℚ) true)
private def leaf_adv330B2Span1p6_0_19 : ReplayLeaf 122 14 := (decodeReplayLeaf 16 2503238283135682410273104149729837696136419217356613083215272090965543075814782922602702085249627288614121855062196111208205285028159463407451484173774941743557436130834176027313879114740218158770340962501987885647326453697954892617291669911515266 (-218298647222944773/50000000000000000:ℚ) true)
private def leaf_adv330B2Span1p6_0_20 : ReplayLeaf 122 14 := (decodeReplayLeaf 16 1700167108955128600075417402745624883958289104638101868852561705291774327326682283489910307876227168603554307297191798785232388323830343424758183857015433523371794325930972936866436018315765387971619614812555462167009877943429185639314133579665675 (-1097674334167192174401/250000000000000000000:ℚ) true)
private def leaf_adv330B2Span1p6_0_21 : ReplayLeaf 122 14 := (decodeReplayLeaf 16 1897439977341771281247290838010844193576478290547947480091687883927672366810590581924943050768312542558566911528858868225300136155275815992411280563432569126228603576972165380351508239329823479715331405334995669402147600762134498269102912552239373 (-1091855176637240645961/250000000000000000000:ℚ) true)

private def tree_adv330B2Span1p6_0 : ChartTree 122 14 :=
  .split 2 false
    (.split 1 false
      (.split 2 true
        (.split 1 true
          (.split 0 false
            (.split 0 true
              (.split 2 true
                (.split 1 false
                  (.split 2 false
                    (.split 1 true
                      (.leaf leaf_adv330B2Span1p6_0_0)
                      (.leaf leaf_adv330B2Span1p6_0_1))
                    (.leaf leaf_adv330B2Span1p6_0_2))
                  (.leaf leaf_adv330B2Span1p6_0_3))
                (.leaf leaf_adv330B2Span1p6_0_4))
              (.leaf leaf_adv330B2Span1p6_0_5))
            (.leaf leaf_adv330B2Span1p6_0_6))
          (.leaf leaf_adv330B2Span1p6_0_7))
        (.leaf leaf_adv330B2Span1p6_0_8))
      (.split 1 true
        (.leaf leaf_adv330B2Span1p6_0_9)
        (.split 2 true
          (.leaf leaf_adv330B2Span1p6_0_10)
          (.leaf leaf_adv330B2Span1p6_0_11))))
    (.split 1 false
      (.split 2 true
        (.split 1 true
          (.leaf leaf_adv330B2Span1p6_0_12)
          (.leaf leaf_adv330B2Span1p6_0_13))
        (.split 1 true
          (.leaf leaf_adv330B2Span1p6_0_14)
          (.leaf leaf_adv330B2Span1p6_0_15)))
      (.split 2 true
        (.split 1 true
          (.leaf leaf_adv330B2Span1p6_0_16)
          (.leaf leaf_adv330B2Span1p6_0_17))
        (.split 1 true
          (.leaf leaf_adv330B2Span1p6_0_18)
          (.split 0 true
            (.split 0 false
              (.leaf leaf_adv330B2Span1p6_0_19)
              (.leaf leaf_adv330B2Span1p6_0_20))
            (.leaf leaf_adv330B2Span1p6_0_21)))))

private theorem support_adv330B2Span1p6_0 : ∀ j, ((model_adv330B2Span1p6_0.support j).witness).Valid supportGridAdverse375BLower330B2Span1N64 (137/97:ℚ) := by
  decide +kernel

private theorem leaf_adv330B2Span1p6_0_0_valid : leaf_adv330B2Span1p6_0_0.Valid model_adv330B2Span1p6_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span1p6_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false) leaf_adv330B2Span1p6_0_0 (by decide +kernel)
private theorem leaf_adv330B2Span1p6_0_1_valid : leaf_adv330B2Span1p6_0_1.Valid model_adv330B2Span1p6_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span1p6_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_adv330B2Span1p6_0_1 (by decide +kernel)
private theorem leaf_adv330B2Span1p6_0_2_valid : leaf_adv330B2Span1p6_0_2.Valid model_adv330B2Span1p6_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span1p6_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv330B2Span1p6_0_2 (by decide +kernel)
private theorem leaf_adv330B2Span1p6_0_3_valid : leaf_adv330B2Span1p6_0_3.Valid model_adv330B2Span1p6_0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span1p6_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_adv330B2Span1p6_0_3 (by decide +kernel)
private theorem leaf_adv330B2Span1p6_0_4_valid : leaf_adv330B2Span1p6_0_4.Valid model_adv330B2Span1p6_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span1p6_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true true) leaf_adv330B2Span1p6_0_4 (by decide +kernel)
private theorem leaf_adv330B2Span1p6_0_5_valid : leaf_adv330B2Span1p6_0_5.Valid model_adv330B2Span1p6_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span1p6_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true) leaf_adv330B2Span1p6_0_5 (by decide +kernel)
private theorem leaf_adv330B2Span1p6_0_6_valid : leaf_adv330B2Span1p6_0_6.Valid model_adv330B2Span1p6_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span1p6_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true) leaf_adv330B2Span1p6_0_6 (by decide +kernel)
private theorem leaf_adv330B2Span1p6_0_7_valid : leaf_adv330B2Span1p6_0_7.Valid model_adv330B2Span1p6_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span1p6_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_adv330B2Span1p6_0_7 (by decide +kernel)
private theorem leaf_adv330B2Span1p6_0_8_valid : leaf_adv330B2Span1p6_0_8.Valid model_adv330B2Span1p6_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span1p6_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_adv330B2Span1p6_0_8 (by decide +kernel)
private theorem leaf_adv330B2Span1p6_0_9_valid : leaf_adv330B2Span1p6_0_9.Valid model_adv330B2Span1p6_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span1p6_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) leaf_adv330B2Span1p6_0_9 (by decide +kernel)
private theorem leaf_adv330B2Span1p6_0_10_valid : leaf_adv330B2Span1p6_0_10.Valid model_adv330B2Span1p6_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span1p6_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) leaf_adv330B2Span1p6_0_10 (by decide +kernel)
private theorem leaf_adv330B2Span1p6_0_11_valid : leaf_adv330B2Span1p6_0_11.Valid model_adv330B2Span1p6_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span1p6_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_adv330B2Span1p6_0_11 (by decide +kernel)
private theorem leaf_adv330B2Span1p6_0_12_valid : leaf_adv330B2Span1p6_0_12.Valid model_adv330B2Span1p6_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span1p6_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 1 true false) leaf_adv330B2Span1p6_0_12 (by decide +kernel)
private theorem leaf_adv330B2Span1p6_0_13_valid : leaf_adv330B2Span1p6_0_13.Valid model_adv330B2Span1p6_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span1p6_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_adv330B2Span1p6_0_13 (by decide +kernel)
private theorem leaf_adv330B2Span1p6_0_14_valid : leaf_adv330B2Span1p6_0_14.Valid model_adv330B2Span1p6_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span1p6_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false) leaf_adv330B2Span1p6_0_14 (by decide +kernel)
private theorem leaf_adv330B2Span1p6_0_15_valid : leaf_adv330B2Span1p6_0_15.Valid model_adv330B2Span1p6_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span1p6_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) leaf_adv330B2Span1p6_0_15 (by decide +kernel)
private theorem leaf_adv330B2Span1p6_0_16_valid : leaf_adv330B2Span1p6_0_16.Valid model_adv330B2Span1p6_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span1p6_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false) leaf_adv330B2Span1p6_0_16 (by decide +kernel)
private theorem leaf_adv330B2Span1p6_0_17_valid : leaf_adv330B2Span1p6_0_17.Valid model_adv330B2Span1p6_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span1p6_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true) leaf_adv330B2Span1p6_0_17 (by decide +kernel)
private theorem leaf_adv330B2Span1p6_0_18_valid : leaf_adv330B2Span1p6_0_18.Valid model_adv330B2Span1p6_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span1p6_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false) leaf_adv330B2Span1p6_0_18 (by decide +kernel)
private theorem leaf_adv330B2Span1p6_0_19_valid : leaf_adv330B2Span1p6_0_19.Valid model_adv330B2Span1p6_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span1p6_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false) leaf_adv330B2Span1p6_0_19 (by decide +kernel)
private theorem leaf_adv330B2Span1p6_0_20_valid : leaf_adv330B2Span1p6_0_20.Valid model_adv330B2Span1p6_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span1p6_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true) leaf_adv330B2Span1p6_0_20 (by decide +kernel)
private theorem leaf_adv330B2Span1p6_0_21_valid : leaf_adv330B2Span1p6_0_21.Valid model_adv330B2Span1p6_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span1p6_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true) leaf_adv330B2Span1p6_0_21 (by decide +kernel)

private theorem valid_adv330B2Span1p6_0 : tree_adv330B2Span1p6_0.Valid model_adv330B2Span1p6_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv330B2Span1p6_0_0_valid,leaf_adv330B2Span1p6_0_1_valid⟩,leaf_adv330B2Span1p6_0_2_valid⟩,leaf_adv330B2Span1p6_0_3_valid⟩,leaf_adv330B2Span1p6_0_4_valid⟩,leaf_adv330B2Span1p6_0_5_valid⟩,leaf_adv330B2Span1p6_0_6_valid⟩,leaf_adv330B2Span1p6_0_7_valid⟩,leaf_adv330B2Span1p6_0_8_valid⟩,⟨leaf_adv330B2Span1p6_0_9_valid,⟨leaf_adv330B2Span1p6_0_10_valid,leaf_adv330B2Span1p6_0_11_valid⟩⟩⟩,⟨⟨⟨leaf_adv330B2Span1p6_0_12_valid,leaf_adv330B2Span1p6_0_13_valid⟩,⟨leaf_adv330B2Span1p6_0_14_valid,leaf_adv330B2Span1p6_0_15_valid⟩⟩,⟨⟨leaf_adv330B2Span1p6_0_16_valid,leaf_adv330B2Span1p6_0_17_valid⟩,⟨leaf_adv330B2Span1p6_0_18_valid,⟨⟨leaf_adv330B2Span1p6_0_19_valid,leaf_adv330B2Span1p6_0_20_valid⟩,leaf_adv330B2Span1p6_0_21_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv330B2Span1p6_0 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(137/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B2Span1p6_0.orders model_adv330B2Span1p6_0.signs := by
    simpa only [model_adv330B2Span1p6_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B2Span1p6_0.orders model_adv330B2Span1p6_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B2Span1p6_0.orders model_adv330B2Span1p6_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B2Span1p6_0.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B2Span1p6_0_0_valid
    · exact cap_adv330B2Span1p6_0_1_valid
    · exact cap_adv330B2Span1p6_0_2_valid
    · exact cap_adv330B2Span1p6_0_3_valid
    · exact cap_adv330B2Span1p6_0_4_valid
    · exact cap_adv330B2Span1p6_0_5_valid
    · exact cap_adv330B2Span1p6_0_6_valid
    · exact cap_adv330B2Span1p6_0_7_valid
    · exact cap_adv330B2Span1p6_0_8_valid
    · exact cap_adv330B2Span1p6_0_9_valid
    · exact cap_adv330B2Span1p6_0_10_valid
    · exact cap_adv330B2Span1p6_0_11_valid
    · exact cap_adv330B2Span1p6_0_12_valid
    · exact cap_adv330B2Span1p6_0_13_valid
  have hExtra : model_adv330B2Span1p6_0.extra.eval (chartPoint p X)≤model_adv330B2Span1p6_0.extra.bound := by
    simp only [model_adv330B2Span1p6_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B2Span1p6_0.signs i (model_adv330B2Span1p6_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B2Span1p6_0 p (17/5 : ℝ) (137/40:ℚ) (137/97:ℚ) supportGridAdverse375BLower330B2Span1N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span1N64,support_adv330B2Span1p6_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B2Span1p6_0 valid_adv330B2Span1p6_0
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (17/5 : ℝ)≤p) (hb : p≤(137/40 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,true],![true,false,true]]]
    OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B2Span1p6_0 p ha hb X h

#print axioms solution
