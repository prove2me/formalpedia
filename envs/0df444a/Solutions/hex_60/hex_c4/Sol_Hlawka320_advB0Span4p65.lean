-- Prove2me | solution 1 for Hlawka320.advB0Span4p65
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T13:30:23.513797+00:00
-- url     : https://prove2.me/submissions/27166bcb-6856-4301-99b7-b129f2c2e72c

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
private def cap_adv320B0Span4p65_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1474207/100000000:ℚ),(1474207/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p65_0_0_valid : cap_adv320B0Span4p65_0_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p65_0_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p65_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(322003/100000000:ℚ),(322003/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p65_0_1_valid : cap_adv320B0Span4p65_0_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p65_0_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p65_0_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(19474990069/19531250000:ℚ),(262641/10000000:ℚ),(160859/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p65_0_2_valid : cap_adv320B0Span4p65_0_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p65_0_2) (p:=(16/5:ℚ)) (caps:=![⟨(6442909721/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p65_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1474207/100000000:ℚ),(322003/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p65_0_3_valid : cap_adv320B0Span4p65_0_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p65_0_3) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p65_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(19474990069/19531250000:ℚ),(160859/50000000:ℚ),(262641/10000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p65_0_4_valid : cap_adv320B0Span4p65_0_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p65_0_4) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p65_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(19474990069/19531250000:ℚ),(147291/10000000:ℚ),(262641/10000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p65_0_5_valid : cap_adv320B0Span4p65_0_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p65_0_5) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p65_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(322003/100000000:ℚ),(1474207/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p65_0_6_valid : cap_adv320B0Span4p65_0_6.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p65_0_6) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p65_0_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(19474990069/19531250000:ℚ),(262641/10000000:ℚ),(147291/10000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p65_0_7_valid : cap_adv320B0Span4p65_0_7.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p65_0_7) (p:=(16/5:ℚ)) (caps:=![⟨(6442909721/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p65_0_8 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4872823010887/5000000000000:ℚ),(5824183/50000000:ℚ),(1462393/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p65_0_8_valid : cap_adv320B0Span4p65_0_8.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p65_0_8) (p:=(16/5:ℚ)) (caps:=![⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p65_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4872823010887/5000000000000:ℚ),(1627757/25000000:ℚ),(5824183/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p65_0_9_valid : cap_adv320B0Span4p65_0_9.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p65_0_9) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p65_0_10 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p65_0_10_valid : cap_adv320B0Span4p65_0_10.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p65_0_10) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p65_0_11 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(1474207/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p65_0_11_valid : cap_adv320B0Span4p65_0_11.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p65_0_11) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p65_0_12 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4872823010887/5000000000000:ℚ),(1462393/100000000:ℚ),(5824183/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p65_0_12_valid : cap_adv320B0Span4p65_0_12.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p65_0_12) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p65_0_13 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(1474207/100000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p65_0_13_valid : cap_adv320B0Span4p65_0_13.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p65_0_13) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p65_0_14 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4872823010887/5000000000000:ℚ),(5824183/50000000:ℚ),(1627757/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p65_0_14_valid : cap_adv320B0Span4p65_0_14.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p65_0_14) (p:=(16/5:ℚ)) (caps:=![⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p65_0_15 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(10452569/25000000:ℚ),(3066149/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p65_0_15_valid : cap_adv320B0Span4p65_0_15.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p65_0_15) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p65_0_16 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(24185781/100000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p65_0_16_valid : cap_adv320B0Span4p65_0_16.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p65_0_16) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p65_0_17 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(4595667/20000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p65_0_17_valid : cap_adv320B0Span4p65_0_17.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p65_0_17) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p65_0_18 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(39062500081/39062500000:ℚ),(24185781/100000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p65_0_18_valid : cap_adv320B0Span4p65_0_18.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p65_0_18) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p65_0_19 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(3066149/50000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p65_0_19_valid : cap_adv320B0Span4p65_0_19.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p65_0_19) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p65_0_20 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p65_0_20_valid : cap_adv320B0Span4p65_0_20.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p65_0_20) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p65_0_21 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(10452569/25000000:ℚ),(4595667/20000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p65_0_21_valid : cap_adv320B0Span4p65_0_21.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p65_0_21) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span4p65_0 : ChartReplay 64 100 22 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span4N64 (by decide) (129/89:ℚ) 435098630244856911002782293956139647512380161311214270841813157568791879913001815128911801467279106101137582065422818832281941089280527986487434020442086998341167450479232068277742938143064130367782170998309393010504190164147532312402837154579532081081273890160401854596260824758842698110685986165522737312654777297433858153106819383001915864545509876636624503797097516691936920362233829973046306865735411935622844486339908873139573970201170846619959232031751337438959919198989830010778408632568084258811126114183618677325581232301677617335327135472746178238397305322895879435625387152866771034677951503079705321012939110718697936014210895095042294531758309330861847759503689973735186653276319913051383971260565365792576163616814121540087050554067831054361950995337578827958845696513604929692618059771074532615138759453449889589424842297122973345628173319977717764015006853337651022489040487281350407447848973519298365575460903500627696253479861874897588262007804782623740514887155654800936952285869473465741327905667078741740974025983150757411922312154264447916147947793054481342118946471662411979455423649355222092229891853387345807336816139192717938380747059784987465730789840890814042940111977668133239179107966129958838264401790219514341967980469627608742876127147930376013583829385762244628968748553130337933313279447387097584483574364487607822385747640220642533207016845170699334294003350389161714611536713751139419171152089694983664373028681522095892530097840074178650498507628444530923081250333126824920474102317141252450881793081369550499745098298823785566413063616218394551723139332912877112507443822150155865457199297277358886974739685561661620513085953775983409274800603955693930601106205351596335214303545930988146478912995291943516813618322121029220666938233055461340277666178551654126652460905818181842486017203704613037491916960788488998592420509161987473497531336135333773708289354691058787300950214395952574910555568341643515476767319787285542824634528896895985647511508057845610776224968134412043355321957144691824060489841589549306019490533509695660004027815912694281676827728667477045380511997072863746634660381894576950384425796516766292660152919178074093667248901493885899045944203839728396211049216816791792877610545593667063063240266644462674895156502630270386010959289337049164290516008151467219020854339709174169109021511867836851186213839449863453884597758245164978684116551770651013145198222770811051657938530081856601491206846444981748637775508681772306242316476929653768439694219597444804556385998978801467844972480490301140108050856619888588331930420023867 j.val
  caps := ![cap_adv320B0Span4p65_0_0,cap_adv320B0Span4p65_0_1,cap_adv320B0Span4p65_0_2,cap_adv320B0Span4p65_0_3,cap_adv320B0Span4p65_0_4,cap_adv320B0Span4p65_0_5,cap_adv320B0Span4p65_0_6,cap_adv320B0Span4p65_0_7,cap_adv320B0Span4p65_0_8,cap_adv320B0Span4p65_0_9,cap_adv320B0Span4p65_0_10,cap_adv320B0Span4p65_0_11,cap_adv320B0Span4p65_0_12,cap_adv320B0Span4p65_0_13,cap_adv320B0Span4p65_0_14,cap_adv320B0Span4p65_0_15,cap_adv320B0Span4p65_0_16,cap_adv320B0Span4p65_0_17,cap_adv320B0Span4p65_0_18,cap_adv320B0Span4p65_0_19,cap_adv320B0Span4p65_0_20,cap_adv320B0Span4p65_0_21]
  extra := asRow 0 0

private def leaf_adv320B0Span4p65_0_0 : ReplayLeaf 100 22 := (decodeReplayLeaf 16 3453915411824122305446730990130746611340234235438533499057260195977683190171136380512138588482207144459296363996191908557454778705482599278195121470847232145729327793523927134144248574598930773320128208628970737408407493666042594132332610037485698 (-497263300749582147/125000000000000000:ℚ) true)
private def leaf_adv320B0Span4p65_0_1 : ReplayLeaf 100 22 := (decodeReplayLeaf 16 3451724291862705878071830526455744470481532998828485203440540849390759323605550157921162499696532554551773616764346830814301981802834115868205152915951973483276269697542554208987490039543134878108145226330567558381443785713624993102489515242291330 (-496947844172757261/125000000000000000:ℚ) true)
private def leaf_adv320B0Span4p65_0_2 : ReplayLeaf 100 22 := (decodeReplayLeaf 16 3449399603237179866493871970668872004919506606273786926150366217957831421879007719622400263821206710572482709767121085691895380507643816637512911820553251135054392497530363248615723624927793385994621013004264747800985821493363677333993355310100610 (-62076644828934393/15625000000000000:ℚ) true)
private def leaf_adv320B0Span4p65_0_3 : ReplayLeaf 100 22 := (decodeReplayLeaf 16 3425593697740681308658672986687777398436047166445638252462235030587931018960296047117347174998387024554677534788017847352196259439361019538048883157459324074087231516388987381539784633550528925318593641951107859823628318035808012790057397185519746 (-4931858089266741/1250000000000000:ℚ) true)
private def leaf_adv320B0Span4p65_0_4 : ReplayLeaf 100 22 := (decodeReplayLeaf 16 3451516645725756626100907006786595474513755941849558055736003250349877030032282645822610481271075875120277122794895445560094199746350769106523550646707767861950752607950486025924757900344631671511686970623094483361807397218607916120897389751439490 (-993835889213295897/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p65_0_5 : ReplayLeaf 100 22 := (decodeReplayLeaf 16 3420845055634146904166228292044218646343562742425287304376200544287030126603928967886552748636477995988953633771918950701216750650778249147513619959395911857872392174823781059110452794883992383362709854259148199418433087886006438699289341048434816 (-492502142570684097/125000000000000000:ℚ) true)
private def leaf_adv320B0Span4p65_0_6 : ReplayLeaf 100 22 := (decodeReplayLeaf 16 3364729702954031030159064867656118928081688360649432604957093433593402107785062385678920447152453093525522480315715765764983323151897016807856607838129308352150194991633488227400457992209618910187556631462734957587586946919244002053924550940045442 (-968846326113771009/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p65_0_7 : ReplayLeaf 100 22 := (decodeReplayLeaf 16 3438893208808648509870509606945943893042005565371423822233634490818457378603143136815708095663546461402295973373097681042775321386738732463162283754324730875267479105290536270778147465095633612361660332001822044824031774510057314887749841163112578 (-2475502744129203/625000000000000:ℚ) true)
private def leaf_adv320B0Span4p65_0_8 : ReplayLeaf 100 22 := (decodeReplayLeaf 16 3423214414746986811555411129002811022178086707360680253345481695551120674605663216708780545182835589308411594974875105495618498178669526728274512672785227105260676634083385160227943634162396460068783577201058657766807503774998284751950317086167170 (-7885491988739829/2000000000000000:ℚ) true)
private def leaf_adv320B0Span4p65_0_9 : ReplayLeaf 100 22 := (decodeReplayLeaf 16 3375441842093521292396258653765187459402462673151937406604356812610040035798652338722730007587730468685682999854290451132533073913724211515482974910616389763716748953279840510619225747651075029335168949326380029742583173009985843320969932966850690 (-38877232349905791/10000000000000000:ℚ) true)
private def leaf_adv320B0Span4p65_0_10 : ReplayLeaf 100 22 := (decodeReplayLeaf 16 3446554028077948438447244919122501588299008503604503452611445477537328214515120883925157269011596534887589228270385567550474266943214000136476642086297906664608193533299336061749964663711797611852141218088336332558738733269384346858540957792469120 (-992406952077977781/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p65_0_11 : ReplayLeaf 100 22 := (decodeReplayLeaf 16 3357508321464015696749752892985484374769838739479722819465960212400023140238730253494700946665818867534346005748389914237631257979017796800644880678480518391963195031574893776771081811992082996551869028467033004493450286975754764975195587890544768 (-483383482407470889/125000000000000000:ℚ) true)
private def leaf_adv320B0Span4p65_0_12 : ReplayLeaf 100 22 := (decodeReplayLeaf 16 3434884690257232266158527268053772177770061187428007081001172900888073452082289232291301063344215541901362191716332191742684094587763392248176065868673058115775043192602919942255383731841829494154040876372013088589073269325829430371348054522241154 (-9890468737246689/2500000000000000:ℚ) true)
private def leaf_adv320B0Span4p65_0_13 : ReplayLeaf 100 22 := (decodeReplayLeaf 16 3372608352710449218271186592984295085135715469642196252080972062785936799338516535437397960919735276525778809458535263120816006889693513472805309592469458496617250830002365157165413789071833526823925944460358615264155691268057356893078851542769794 (-485557451179819857/125000000000000000:ℚ) true)
private def leaf_adv320B0Span4p65_0_14 : ReplayLeaf 100 22 := (decodeReplayLeaf 16 3397115780209762966511363046178227232641888814985350854622626652319648187288439781941020813637974250007600389598856162733361022399175078695113332961675783904078989142978808564424769644970942163153200584648324716417472744909140833674328863780376706 (-391268646258695193123/100000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p65_0_15 : ReplayLeaf 100 22 := (decodeReplayLeaf 16 3418822094661709662400348136873595068645072171047154468652613183639920653104246841747290037115063701777959586944276112464273718092348254639448925766099847877379830586084489237968758923423357662836624046016323848127470948007396446687760400910073986 (-984421767194541/250000000000000:ℚ) true)
private def leaf_adv320B0Span4p65_0_16 : ReplayLeaf 100 22 := (decodeReplayLeaf 16 3443564126871949153816765177615492170850808040978309788031744448474608169727311897441401254420516899804696773673239353173931703424886069973827129330003170873904214290009065602678341845660791338706390324603599879833652034167464801342384183208976514 (-495773022685930011/125000000000000000:ℚ) true)
private def leaf_adv320B0Span4p65_0_17 : ReplayLeaf 100 22 := (decodeReplayLeaf 16 3141184180481625376037560835172792594402915816726516847258037951996125225533881450571660354188484225440868556549616363365331340227437691495041909255797270722428208291698096344594259377991348793479288234626832123807974150617079601124945643689582722 (-123268638056506024113/31250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p65_0_18 : ReplayLeaf 100 22 := (decodeReplayLeaf 16 3320908814447713143451941506566996932706959199553121930347696959959769113129490287166783356076646641111932107612931192230629012793277422738187869316569611714422712304722840062351955930554372085397485565676668573142981305069584585389825886122094722 (-239057117537971077/62500000000000000:ℚ) true)

private def tree_adv320B0Span4p65_0 : ChartTree 100 22 :=
  .split 2 false
    (.split 1 true
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.split 0 false
              (.split 2 false
                (.split 1 true
                  (.split 2 true
                    (.split 1 false
                      (.split 0 true
                        (.split 0 false
                          (.split 2 false
                            (.split 1 true
                              (.split 2 true
                                (.split 1 false
                                  (.leaf leaf_adv320B0Span4p65_0_0)
                                  (.leaf leaf_adv320B0Span4p65_0_1))
                                (.leaf leaf_adv320B0Span4p65_0_2))
                              (.leaf leaf_adv320B0Span4p65_0_3))
                            (.leaf leaf_adv320B0Span4p65_0_4))
                          (.leaf leaf_adv320B0Span4p65_0_5))
                        (.leaf leaf_adv320B0Span4p65_0_6))
                      (.leaf leaf_adv320B0Span4p65_0_7))
                    (.leaf leaf_adv320B0Span4p65_0_8))
                  (.leaf leaf_adv320B0Span4p65_0_9))
                (.leaf leaf_adv320B0Span4p65_0_10))
              (.leaf leaf_adv320B0Span4p65_0_11))
            (.leaf leaf_adv320B0Span4p65_0_12))
          (.leaf leaf_adv320B0Span4p65_0_13))
        (.leaf leaf_adv320B0Span4p65_0_14))
      (.leaf leaf_adv320B0Span4p65_0_15))
    (.split 1 true
      (.split 1 false
        (.leaf leaf_adv320B0Span4p65_0_16)
        (.leaf leaf_adv320B0Span4p65_0_17))
      (.leaf leaf_adv320B0Span4p65_0_18))

private theorem support_adv320B0Span4p65_0 : ∀ j, ((model_adv320B0Span4p65_0.support j).witness).Valid supportGridAdverse375BLower320B0Span4N64 (129/89:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span4p65_0_0_valid : leaf_adv320B0Span4p65_0_0.Valid model_adv320B0Span4p65_0 (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p65_0) (R:=((((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false) leaf_adv320B0Span4p65_0_0 (by decide +kernel)
private theorem leaf_adv320B0Span4p65_0_1_valid : leaf_adv320B0Span4p65_0_1.Valid model_adv320B0Span4p65_0 (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p65_0) (R:=((((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv320B0Span4p65_0_1 (by decide +kernel)
private theorem leaf_adv320B0Span4p65_0_2_valid : leaf_adv320B0Span4p65_0_2.Valid model_adv320B0Span4p65_0 ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p65_0) (R:=(((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv320B0Span4p65_0_2 (by decide +kernel)
private theorem leaf_adv320B0Span4p65_0_3_valid : leaf_adv320B0Span4p65_0_3.Valid model_adv320B0Span4p65_0 (((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p65_0) (R:=((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_adv320B0Span4p65_0_3 (by decide +kernel)
private theorem leaf_adv320B0Span4p65_0_4_valid : leaf_adv320B0Span4p65_0_4.Valid model_adv320B0Span4p65_0 ((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p65_0) (R:=(((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) leaf_adv320B0Span4p65_0_4 (by decide +kernel)
private theorem leaf_adv320B0Span4p65_0_5_valid : leaf_adv320B0Span4p65_0_5.Valid model_adv320B0Span4p65_0 (((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p65_0) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv320B0Span4p65_0_5 (by decide +kernel)
private theorem leaf_adv320B0Span4p65_0_6_valid : leaf_adv320B0Span4p65_0_6.Valid model_adv320B0Span4p65_0 ((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p65_0) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_adv320B0Span4p65_0_6 (by decide +kernel)
private theorem leaf_adv320B0Span4p65_0_7_valid : leaf_adv320B0Span4p65_0_7.Valid model_adv320B0Span4p65_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p65_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv320B0Span4p65_0_7 (by decide +kernel)
private theorem leaf_adv320B0Span4p65_0_8_valid : leaf_adv320B0Span4p65_0_8.Valid model_adv320B0Span4p65_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p65_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv320B0Span4p65_0_8 (by decide +kernel)
private theorem leaf_adv320B0Span4p65_0_9_valid : leaf_adv320B0Span4p65_0_9.Valid model_adv320B0Span4p65_0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p65_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_adv320B0Span4p65_0_9 (by decide +kernel)
private theorem leaf_adv320B0Span4p65_0_10_valid : leaf_adv320B0Span4p65_0_10.Valid model_adv320B0Span4p65_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p65_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_adv320B0Span4p65_0_10 (by decide +kernel)
private theorem leaf_adv320B0Span4p65_0_11_valid : leaf_adv320B0Span4p65_0_11.Valid model_adv320B0Span4p65_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p65_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B0Span4p65_0_11 (by decide +kernel)
private theorem leaf_adv320B0Span4p65_0_12_valid : leaf_adv320B0Span4p65_0_12.Valid model_adv320B0Span4p65_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p65_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true) leaf_adv320B0Span4p65_0_12 (by decide +kernel)
private theorem leaf_adv320B0Span4p65_0_13_valid : leaf_adv320B0Span4p65_0_13.Valid model_adv320B0Span4p65_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p65_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true) leaf_adv320B0Span4p65_0_13 (by decide +kernel)
private theorem leaf_adv320B0Span4p65_0_14_valid : leaf_adv320B0Span4p65_0_14.Valid model_adv320B0Span4p65_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p65_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv320B0Span4p65_0_14 (by decide +kernel)
private theorem leaf_adv320B0Span4p65_0_15_valid : leaf_adv320B0Span4p65_0_15.Valid model_adv320B0Span4p65_0 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p65_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) leaf_adv320B0Span4p65_0_15 (by decide +kernel)
private theorem leaf_adv320B0Span4p65_0_16_valid : leaf_adv320B0Span4p65_0_16.Valid model_adv320B0Span4p65_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p65_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 1 false false) leaf_adv320B0Span4p65_0_16 (by decide +kernel)
private theorem leaf_adv320B0Span4p65_0_17_valid : leaf_adv320B0Span4p65_0_17.Valid model_adv320B0Span4p65_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p65_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 1 false true) leaf_adv320B0Span4p65_0_17 (by decide +kernel)
private theorem leaf_adv320B0Span4p65_0_18_valid : leaf_adv320B0Span4p65_0_18.Valid model_adv320B0Span4p65_0 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p65_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true true) leaf_adv320B0Span4p65_0_18 (by decide +kernel)

private theorem valid_adv320B0Span4p65_0 : tree_adv320B0Span4p65_0.Valid model_adv320B0Span4p65_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B0Span4p65_0_0_valid,leaf_adv320B0Span4p65_0_1_valid⟩,leaf_adv320B0Span4p65_0_2_valid⟩,leaf_adv320B0Span4p65_0_3_valid⟩,leaf_adv320B0Span4p65_0_4_valid⟩,leaf_adv320B0Span4p65_0_5_valid⟩,leaf_adv320B0Span4p65_0_6_valid⟩,leaf_adv320B0Span4p65_0_7_valid⟩,leaf_adv320B0Span4p65_0_8_valid⟩,leaf_adv320B0Span4p65_0_9_valid⟩,leaf_adv320B0Span4p65_0_10_valid⟩,leaf_adv320B0Span4p65_0_11_valid⟩,leaf_adv320B0Span4p65_0_12_valid⟩,leaf_adv320B0Span4p65_0_13_valid⟩,leaf_adv320B0Span4p65_0_14_valid⟩,leaf_adv320B0Span4p65_0_15_valid⟩,⟨⟨leaf_adv320B0Span4p65_0_16_valid,leaf_adv320B0Span4p65_0_17_valid⟩,leaf_adv320B0Span4p65_0_18_valid⟩⟩

theorem middlePrimal_replay_adv320B0Span4p65_0 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(129/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span4p65_0.orders model_adv320B0Span4p65_0.signs := by
    simpa only [model_adv320B0Span4p65_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span4p65_0.orders model_adv320B0Span4p65_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span4p65_0.orders model_adv320B0Span4p65_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span4p65_0.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span4p65_0_0_valid
    · exact cap_adv320B0Span4p65_0_1_valid
    · exact cap_adv320B0Span4p65_0_2_valid
    · exact cap_adv320B0Span4p65_0_3_valid
    · exact cap_adv320B0Span4p65_0_4_valid
    · exact cap_adv320B0Span4p65_0_5_valid
    · exact cap_adv320B0Span4p65_0_6_valid
    · exact cap_adv320B0Span4p65_0_7_valid
    · exact cap_adv320B0Span4p65_0_8_valid
    · exact cap_adv320B0Span4p65_0_9_valid
    · exact cap_adv320B0Span4p65_0_10_valid
    · exact cap_adv320B0Span4p65_0_11_valid
    · exact cap_adv320B0Span4p65_0_12_valid
    · exact cap_adv320B0Span4p65_0_13_valid
    · exact cap_adv320B0Span4p65_0_14_valid
    · exact cap_adv320B0Span4p65_0_15_valid
    · exact cap_adv320B0Span4p65_0_16_valid
    · exact cap_adv320B0Span4p65_0_17_valid
    · exact cap_adv320B0Span4p65_0_18_valid
    · exact cap_adv320B0Span4p65_0_19_valid
    · exact cap_adv320B0Span4p65_0_20_valid
    · exact cap_adv320B0Span4p65_0_21_valid
  have hExtra : model_adv320B0Span4p65_0.extra.eval (chartPoint p X)≤model_adv320B0Span4p65_0.extra.bound := by
    simp only [model_adv320B0Span4p65_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span4p65_0.signs i (model_adv320B0Span4p65_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span4p65_0 p (16/5 : ℝ) (129/40:ℚ) (129/89:ℚ) supportGridAdverse375BLower320B0Span4N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span4N64,support_adv320B0Span4p65_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span4p65_0 valid_adv320B0Span4p65_0
private def model_adv320B0Span4p65_1 : ChartReplay 64 50 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span4N64 (by decide) (129/89:ℚ) 14788932647639389066998620538899956182898904282315711950329175450149992016582804044584433298617902651051397022713413462555857628768517943373865756094812561004318954953978907914739769256959208187683402723772745882239861179728227288378867201249379146237949488221749251590828699671794514681528614169223653544158244059100152660722649329637703589250370020369245959153467306843701853576669753680225619068828298890941622247804140769622286864232576048124774807296518133659211603285894010125987181133672342888315431088692019502920389832004002901011244349672313258173120141933287254960969630846672665918900144896235434119982575951467726101563718094054175101690143340341259309185972379631833371144136279959889154493079325784827354759065597310878195921696102621235840979072492603786987936815660561317088244314235986780613849362192942634823979086053991773335950239950113586229749358148439461288165934011062893994239780882115451377067062965121996980033545010260306937244333257549889066497852007128527945964564057002605287486407954597190878044841050808034927641561065476267875547163833151450042049915884582704148082682978018719488136456455747800642559678842232072938084490419435999915005873962588080574573591994280439157305492704531082623221266705413901381769236104727590080058855793144843189229290481948673261 j.val
  caps := ![cap_adv320B0Span4p65_0_0,cap_adv320B0Span4p65_0_8,cap_adv320B0Span4p65_0_11,cap_adv320B0Span4p65_0_9,cap_adv320B0Span4p65_0_10,cap_adv320B0Span4p65_0_15,cap_adv320B0Span4p65_0_16,cap_adv320B0Span4p65_0_17,cap_adv320B0Span4p65_0_18]
  extra := asRow 0 0

private def leaf_adv320B0Span4p65_1_0 : ReplayLeaf 50 9 := (decodeReplayLeaf 16 3451260109498610191439573278292672443760993857364987883420885991895088243134272296168478502942590727821794675216871604811192953453967820198099387643080636402129332741132600238880727316391493801286837718821152904123923767750392102327914977099694210 (-19875240760100043/5000000000000000:ℚ) true)
private def leaf_adv320B0Span4p65_1_1 : ReplayLeaf 50 9 := (decodeReplayLeaf 16 3422632317924540941758035839991165754982196121831257655576160859817925484340513844053401452721724613787681841963928552175626108888946106282850832783707628933818935485151694389501445859664294671653207813192168347159785849182367661588444693993795712 (-492759448427585403/125000000000000000:ℚ) true)
private def leaf_adv320B0Span4p65_1_2 : ReplayLeaf 50 9 := (decodeReplayLeaf 16 3424877745737882415886027812659893253220393271308718810948094585836793328006718225063647874758572484836626555254837633055374160376018780203638047160397318206695286988312100383778790670349331797918643907170351467452350293905334995786971324487356544 (-986165449454766369/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p65_1_3 : ReplayLeaf 50 9 := (decodeReplayLeaf 16 3418863509282600835738539782946563823314613234783028215755970144507502108261406218620266644799505899345306821080845037682737267768642628461520589775832107848659822467646205624485792753063144392257043394308155843353744177043052002318767842915848322 (-9844336942129251/2500000000000000:ℚ) true)
private def leaf_adv320B0Span4p65_1_4 : ReplayLeaf 50 9 := (decodeReplayLeaf 16 3338370807478474492109260639071996640242088749361379787433808545210354313582614682511041779877044666095258247657657535804799845082919385005934563296314451833724494623035477842371965790525923852027468170558580955419227794797854335487217390213173378 (-961256484253654953/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p65_1_5 : ReplayLeaf 50 9 := (decodeReplayLeaf 16 3339860223108555755340049160533367376869722499619014267870853741652500696435403795890465115499451658137440341330585654748312155370169409275649580225661401588349764173195901804527444327592368122726000321690090394321733545386549975418203351691440258 (-480842674436137611/125000000000000000:ℚ) true)
private def leaf_adv320B0Span4p65_1_6 : ReplayLeaf 50 9 := (decodeReplayLeaf 16 3337780010980949245780680690046591827147741587150902069383930694757923912232630667842022435454795119238684140889618369472092805542022447054462475935896052933694383639827834436830470521521721567406905134891504569573435193912434814207884607030284418 (-38443455083262843/10000000000000000:ℚ) true)
private def leaf_adv320B0Span4p65_1_7 : ReplayLeaf 50 9 := (decodeReplayLeaf 16 3334441706020831477861893299805553123926235968440476349929168020074269696270783920528881170790747462257422766821222930107219423573858879424023546579612285337786165354871691434160773899968744556159079115306857044708503397525594449996605986586001538 (-480062559288164061/125000000000000000:ℚ) true)
private def leaf_adv320B0Span4p65_1_8 : ReplayLeaf 50 9 := (decodeReplayLeaf 16 3375736432887411181852014213683065130249089036749124485751088648815830073904025370084570734868453777068485106810096478176694258527302182295650037384196167147204663226314886972926094503588610995687333373296777147771186732665895980566154012657750144 (-1944031232811275774037/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p65_1_9 : ReplayLeaf 50 9 := (decodeReplayLeaf 16 3407281611010522389182261490891846775624016513146901936703084318824868327446993439997572079240114395145049171921895065512587957375484894624942270961239326280409003997781049209673539560018710137352093561819808663409360289055375075892022742260326530 (-39243952024331241/10000000000000000:ℚ) true)
private def leaf_adv320B0Span4p65_1_10 : ReplayLeaf 50 9 := (decodeReplayLeaf 16 3297257705864396409864616276543257089784749027909880655514320319408261032590315815710056661200309518882865735388279429370817615554218687179110029333749802742288737435658516835531973724045352860527737739897591580329469892944766104174405414393901186 (-949418319730759863/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p65_1_11 : ReplayLeaf 50 9 := (decodeReplayLeaf 16 3299865654868662324179623093015884790527018854771603781256275655849195453028252325739059989344107998378896005458619376162556808604314934341254311500414197978106295602895941445710518769798383441298147860610246642511500455483243771569716336158150786 (-950169250594445379/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p65_1_12 : ReplayLeaf 50 9 := (decodeReplayLeaf 16 3278532098051672774984576255851801815518918161195858368721910132757471924373728489744467965565125991746684216051053400201021346385369123211651519224974813531998917089488503821510046867094322675869444082603665751889652196473346270319732251872649346 (-37761056394589203/10000000000000000:ℚ) true)

private def tree_adv320B0Span4p65_1 : ChartTree 50 9 :=
  .split 0 true
    (.split 1 true
      (.split 2 true
        (.split 0 false
          (.split 2 false
            (.split 1 false
              (.split 2 true
                (.split 1 true
                  (.split 0 true
                    (.split 1 false
                      (.split 0 false
                        (.split 2 false
                          (.leaf leaf_adv320B0Span4p65_1_0)
                          (.leaf leaf_adv320B0Span4p65_1_1))
                        (.leaf leaf_adv320B0Span4p65_1_2))
                      (.leaf leaf_adv320B0Span4p65_1_3))
                    (.leaf leaf_adv320B0Span4p65_1_4))
                  (.leaf leaf_adv320B0Span4p65_1_5))
                (.leaf leaf_adv320B0Span4p65_1_6))
              (.leaf leaf_adv320B0Span4p65_1_7))
            (.leaf leaf_adv320B0Span4p65_1_8))
          (.leaf leaf_adv320B0Span4p65_1_9))
        (.leaf leaf_adv320B0Span4p65_1_10))
      (.leaf leaf_adv320B0Span4p65_1_11))
    (.leaf leaf_adv320B0Span4p65_1_12)

private theorem support_adv320B0Span4p65_1 : ∀ j, ((model_adv320B0Span4p65_1.support j).witness).Valid supportGridAdverse375BLower320B0Span4N64 (129/89:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span4p65_1_0_valid : leaf_adv320B0Span4p65_1_0.Valid model_adv320B0Span4p65_1 (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p65_1) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false) leaf_adv320B0Span4p65_1_0 (by decide +kernel)
private theorem leaf_adv320B0Span4p65_1_1_valid : leaf_adv320B0Span4p65_1_1.Valid model_adv320B0Span4p65_1 (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p65_1) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_adv320B0Span4p65_1_1 (by decide +kernel)
private theorem leaf_adv320B0Span4p65_1_2_valid : leaf_adv320B0Span4p65_1_2.Valid model_adv320B0Span4p65_1 ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p65_1) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B0Span4p65_1_2 (by decide +kernel)
private theorem leaf_adv320B0Span4p65_1_3_valid : leaf_adv320B0Span4p65_1_3.Valid model_adv320B0Span4p65_1 (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p65_1) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_adv320B0Span4p65_1_3 (by decide +kernel)
private theorem leaf_adv320B0Span4p65_1_4_valid : leaf_adv320B0Span4p65_1_4.Valid model_adv320B0Span4p65_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p65_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) leaf_adv320B0Span4p65_1_4 (by decide +kernel)
private theorem leaf_adv320B0Span4p65_1_5_valid : leaf_adv320B0Span4p65_1_5.Valid model_adv320B0Span4p65_1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p65_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_adv320B0Span4p65_1_5 (by decide +kernel)
private theorem leaf_adv320B0Span4p65_1_6_valid : leaf_adv320B0Span4p65_1_6.Valid model_adv320B0Span4p65_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p65_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_adv320B0Span4p65_1_6 (by decide +kernel)
private theorem leaf_adv320B0Span4p65_1_7_valid : leaf_adv320B0Span4p65_1_7.Valid model_adv320B0Span4p65_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p65_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_adv320B0Span4p65_1_7 (by decide +kernel)
private theorem leaf_adv320B0Span4p65_1_8_valid : leaf_adv320B0Span4p65_1_8.Valid model_adv320B0Span4p65_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p65_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_adv320B0Span4p65_1_8 (by decide +kernel)
private theorem leaf_adv320B0Span4p65_1_9_valid : leaf_adv320B0Span4p65_1_9.Valid model_adv320B0Span4p65_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p65_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true) leaf_adv320B0Span4p65_1_9 (by decide +kernel)
private theorem leaf_adv320B0Span4p65_1_10_valid : leaf_adv320B0Span4p65_1_10.Valid model_adv320B0Span4p65_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p65_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true) leaf_adv320B0Span4p65_1_10 (by decide +kernel)
private theorem leaf_adv320B0Span4p65_1_11_valid : leaf_adv320B0Span4p65_1_11.Valid model_adv320B0Span4p65_1 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p65_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) leaf_adv320B0Span4p65_1_11 (by decide +kernel)
private theorem leaf_adv320B0Span4p65_1_12_valid : leaf_adv320B0Span4p65_1_12.Valid model_adv320B0Span4p65_1 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p65_1) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv320B0Span4p65_1_12 (by decide +kernel)

private theorem valid_adv320B0Span4p65_1 : tree_adv320B0Span4p65_1.Valid model_adv320B0Span4p65_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B0Span4p65_1_0_valid,leaf_adv320B0Span4p65_1_1_valid⟩,leaf_adv320B0Span4p65_1_2_valid⟩,leaf_adv320B0Span4p65_1_3_valid⟩,leaf_adv320B0Span4p65_1_4_valid⟩,leaf_adv320B0Span4p65_1_5_valid⟩,leaf_adv320B0Span4p65_1_6_valid⟩,leaf_adv320B0Span4p65_1_7_valid⟩,leaf_adv320B0Span4p65_1_8_valid⟩,leaf_adv320B0Span4p65_1_9_valid⟩,leaf_adv320B0Span4p65_1_10_valid⟩,leaf_adv320B0Span4p65_1_11_valid⟩,leaf_adv320B0Span4p65_1_12_valid⟩

theorem middlePrimal_replay_adv320B0Span4p65_1 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(129/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span4p65_1.orders model_adv320B0Span4p65_1.signs := by
    simpa only [model_adv320B0Span4p65_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span4p65_1.orders model_adv320B0Span4p65_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span4p65_1.orders model_adv320B0Span4p65_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span4p65_1.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span4p65_0_0_valid
    · exact cap_adv320B0Span4p65_0_8_valid
    · exact cap_adv320B0Span4p65_0_11_valid
    · exact cap_adv320B0Span4p65_0_9_valid
    · exact cap_adv320B0Span4p65_0_10_valid
    · exact cap_adv320B0Span4p65_0_15_valid
    · exact cap_adv320B0Span4p65_0_16_valid
    · exact cap_adv320B0Span4p65_0_17_valid
    · exact cap_adv320B0Span4p65_0_18_valid
  have hExtra : model_adv320B0Span4p65_1.extra.eval (chartPoint p X)≤model_adv320B0Span4p65_1.extra.bound := by
    simp only [model_adv320B0Span4p65_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span4p65_1.signs i (model_adv320B0Span4p65_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span4p65_1 p (16/5 : ℝ) (129/40:ℚ) (129/89:ℚ) supportGridAdverse375BLower320B0Span4N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span4N64,support_adv320B0Span4p65_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span4p65_1 valid_adv320B0Span4p65_1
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
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,false],![true,true,false]],![![true,true,true],![false,true,false],![true,false,false]]]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span4p65_0 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span4p65_1 p ha hb X h

#print axioms solution
