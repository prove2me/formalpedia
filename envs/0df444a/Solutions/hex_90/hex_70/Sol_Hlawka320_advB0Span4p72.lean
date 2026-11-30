-- Prove2me | solution 1 for Hlawka320.advB0Span4p72
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T13:47:05.450499+00:00
-- url     : https://prove2.me/submissions/c1d400a7-1628-4e7b-af3b-9a1aa3a9e08e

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
private def cap_adv320B0Span4p72_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p72_0_0_valid : cap_adv320B0Span4p72_0_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p72_0_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p72_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1474207/100000000:ℚ),(1474207/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p72_0_1_valid : cap_adv320B0Span4p72_0_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p72_0_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p72_0_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4872823010887/5000000000000:ℚ),(5824183/50000000:ℚ),(1462393/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p72_0_2_valid : cap_adv320B0Span4p72_0_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p72_0_2) (p:=(16/5:ℚ)) (caps:=![⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p72_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4872823010887/5000000000000:ℚ),(1462393/100000000:ℚ),(5824183/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p72_0_3_valid : cap_adv320B0Span4p72_0_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p72_0_3) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p72_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(1474207/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p72_0_4_valid : cap_adv320B0Span4p72_0_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p72_0_4) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p72_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(1474207/100000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p72_0_5_valid : cap_adv320B0Span4p72_0_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p72_0_5) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p72_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4872823010887/5000000000000:ℚ),(1627757/25000000:ℚ),(5824183/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p72_0_6_valid : cap_adv320B0Span4p72_0_6.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p72_0_6) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p72_0_7 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4872823010887/5000000000000:ℚ),(5824183/50000000:ℚ),(1627757/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p72_0_7_valid : cap_adv320B0Span4p72_0_7.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p72_0_7) (p:=(16/5:ℚ)) (caps:=![⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p72_0_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(10452569/25000000:ℚ),(3066149/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p72_0_8_valid : cap_adv320B0Span4p72_0_8.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p72_0_8) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p72_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(4595667/20000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p72_0_9_valid : cap_adv320B0Span4p72_0_9.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p72_0_9) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p72_0_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(39062500081/39062500000:ℚ),(24185781/100000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p72_0_10_valid : cap_adv320B0Span4p72_0_10.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p72_0_10) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p72_0_11 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(24185781/100000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p72_0_11_valid : cap_adv320B0Span4p72_0_11.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p72_0_11) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span4p72_0 : ChartReplay 64 57 12 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span4N64 (by decide) (129/89:ℚ) 128411435183850483925014041168276522128763980864483756842357896808191377063841375614770317774348464003351160950863250937014988390204784134836901550260297826354912152101869880285421649123528473552715203338704930702816502306929087242003789595626962513752063689555958818398630327676811105777485348117624463445340068391702437393393286725702568837888870370152385281785347767858759551878038372801407201455150968862992259268190789031361327469157031774068399552536260806373923780482855688164971033857882434445215538538599154973800497263770503223994470903679881566830834836979882971832185753949484023369334984239665776699645696747758127842044097937660611112766671352727636696334772067825873100570809618140732809489626774938566456893745577500206654691791674380939305354413702896125225704390245016813845259916005886105877416843819349874874132033301208142471094658563051656699625685840418939297482200096010606745747205914840532117550912336023320595913080630244307845287070077398013755095732284371834740903179966843703385479704304112974641240468251133194673611333732685774832498415049812942760627264779760712495928251639153845521758178181776917109555883218413075108190115251972583339108491251951077432824306917538881785913467253648125626485993359798306141898442156262012744190056836977700273557169723940609323801244213160253258470268782244749765544436286336550517605755053772424063868597769574386072575889364701189646140858615286457797292132528962628162504224220769067697126132620092186814 j.val
  caps := ![cap_adv320B0Span4p72_0_0,cap_adv320B0Span4p72_0_1,cap_adv320B0Span4p72_0_2,cap_adv320B0Span4p72_0_3,cap_adv320B0Span4p72_0_4,cap_adv320B0Span4p72_0_5,cap_adv320B0Span4p72_0_6,cap_adv320B0Span4p72_0_7,cap_adv320B0Span4p72_0_8,cap_adv320B0Span4p72_0_9,cap_adv320B0Span4p72_0_10,cap_adv320B0Span4p72_0_11]
  extra := asRow 0 0

private def leaf_adv320B0Span4p72_0_0 : ReplayLeaf 57 12 := (decodeReplayLeaf 16 3453126033521767719859208646926279815520312553272763761245054190658803517313197078518267786501673249788332017360946232568715521527125044980329506919763248484807795016688461765046279182219273325636384037999025662954608244100685378795738474504343680 (-994299299489878930449/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_0_1 : ReplayLeaf 57 12 := (decodeReplayLeaf 16 3420166533071738646144874550672019603608561554107038017825573332020036923740825223408211764302030424781288264648528183259383176609464277505954233519188629172245341868245286885669000861255856953798980909100687277885854594892821651418462568917823618 (-492404443854145841451/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_0_2 : ReplayLeaf 57 12 := (decodeReplayLeaf 16 3390683412365063966779767371740516979914041646835072112150204715524678803842351501564735912444489724792878439364921247052679686694582115584608611676085068417543729252371386777957195528236416577776801448567677154149974963393586483557580002109956224 (-976319466680325297/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_0_3 : ReplayLeaf 57 12 := (decodeReplayLeaf 16 3372595146916240388760436609656460597882524937297564487607838642340449300570753941576235632650933542828777497766564067236638039393182148934129029034807208830768878876575018631437818364660901755946006189664961029724806049890982564755802465930952834 (-485555554583690691/125000000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_0_4 : ReplayLeaf 57 12 := (decodeReplayLeaf 16 3428246786077026206515653803413051752074944751947256925913345065676434861262582884854900914387809743749042723756291089467005518492602993721587304234204098719069310927350116567892406052308616732736417034779877296647630459542969207915029769535008898 (-1974271112255087923521/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_0_5 : ReplayLeaf 57 12 := (decodeReplayLeaf 16 3241554884483451347760899161275403837001619758520331159322285000437616633448946029586047763163721395282469696158302796190847672983228390168470876153934939540989609678225406092208339571652218604346539788217352216587458181021570264329012565443362944 (-933379134318007797/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_0_6 : ReplayLeaf 57 12 := (decodeReplayLeaf 16 2891429949139992454093091127971892656921471889211755313530996066270267722011687080431114044556200965841026628680548209895373346137805621719871467239457952720114284924770737517382569499782739766669040054666932313286668795536827104479714185119854722 (-832563538883053647/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_0_7 : ReplayLeaf 57 12 := (decodeReplayLeaf 16 3393287350141898117253898593790470148215391409340953141457185839362157576160323491859203928087762929300618162487067017073357798869407442806904829805031533825695046725810663149241853124292715264882494849324356701553031584211989478333991596515418242 (-977069248767020103/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_0_8 : ReplayLeaf 57 12 := (decodeReplayLeaf 16 3440901843968827803762735382599441832601112275604705020954746904454731684784542147584461674280611979050572198832684120550465505152325069267425084464156215320963793839247523583993924448983829896782456945813593982935044377136192561982897787326943362 (-3963117782331909/1000000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_0_9 : ReplayLeaf 57 12 := (decodeReplayLeaf 16 3356568574226813200320795876727641551598399508977035654442728799272732511210325825208708198138793999752502477426273963561956634592058008127537639308421312917837281236066023395246053937716115549299685516860479215386674726101350185950071992454066306 (-966496399874317653/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_0_10 : ReplayLeaf 57 12 := (decodeReplayLeaf 16 3422075200109287436052230643865536151079465349580589075741534491504984513576481766925993641339223584717391782256860849945123156042201797804051466931473144082774529383020453393544238605146965282823971545222752226232044259596607156487947981329375362 (-492679239018167871/125000000000000000:ℚ) true)

private def tree_adv320B0Span4p72_0 : ChartTree 57 12 :=
  .split 1 true
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.split 0 true
            (.split 0 false
              (.split 1 false
                (.split 2 true
                  (.split 1 true
                    (.split 2 false
                      (.leaf leaf_adv320B0Span4p72_0_0)
                      (.leaf leaf_adv320B0Span4p72_0_1))
                    (.leaf leaf_adv320B0Span4p72_0_2))
                  (.leaf leaf_adv320B0Span4p72_0_3))
                (.leaf leaf_adv320B0Span4p72_0_4))
              (.leaf leaf_adv320B0Span4p72_0_5))
            (.leaf leaf_adv320B0Span4p72_0_6))
          (.leaf leaf_adv320B0Span4p72_0_7))
        (.leaf leaf_adv320B0Span4p72_0_8))
      (.leaf leaf_adv320B0Span4p72_0_9))
    (.leaf leaf_adv320B0Span4p72_0_10)

private theorem support_adv320B0Span4p72_0 : ∀ j, ((model_adv320B0Span4p72_0.support j).witness).Valid supportGridAdverse375BLower320B0Span4N64 (129/89:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span4p72_0_0_valid : leaf_adv320B0Span4p72_0_0.Valid model_adv320B0Span4p72_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false) leaf_adv320B0Span4p72_0_0 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_0_1_valid : leaf_adv320B0Span4p72_0_1.Valid model_adv320B0Span4p72_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv320B0Span4p72_0_1 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_0_2_valid : leaf_adv320B0Span4p72_0_2.Valid model_adv320B0Span4p72_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_adv320B0Span4p72_0_2 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_0_3_valid : leaf_adv320B0Span4p72_0_3.Valid model_adv320B0Span4p72_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true) leaf_adv320B0Span4p72_0_3 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_0_4_valid : leaf_adv320B0Span4p72_0_4.Valid model_adv320B0Span4p72_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_adv320B0Span4p72_0_4 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_0_5_valid : leaf_adv320B0Span4p72_0_5.Valid model_adv320B0Span4p72_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true) leaf_adv320B0Span4p72_0_5 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_0_6_valid : leaf_adv320B0Span4p72_0_6.Valid model_adv320B0Span4p72_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_adv320B0Span4p72_0_6 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_0_7_valid : leaf_adv320B0Span4p72_0_7.Valid model_adv320B0Span4p72_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv320B0Span4p72_0_7 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_0_8_valid : leaf_adv320B0Span4p72_0_8.Valid model_adv320B0Span4p72_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv320B0Span4p72_0_8 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_0_9_valid : leaf_adv320B0Span4p72_0_9.Valid model_adv320B0Span4p72_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) leaf_adv320B0Span4p72_0_9 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_0_10_valid : leaf_adv320B0Span4p72_0_10.Valid model_adv320B0Span4p72_0 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv320B0Span4p72_0_10 (by decide +kernel)

private theorem valid_adv320B0Span4p72_0 : tree_adv320B0Span4p72_0.Valid model_adv320B0Span4p72_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B0Span4p72_0_0_valid,leaf_adv320B0Span4p72_0_1_valid⟩,leaf_adv320B0Span4p72_0_2_valid⟩,leaf_adv320B0Span4p72_0_3_valid⟩,leaf_adv320B0Span4p72_0_4_valid⟩,leaf_adv320B0Span4p72_0_5_valid⟩,leaf_adv320B0Span4p72_0_6_valid⟩,leaf_adv320B0Span4p72_0_7_valid⟩,leaf_adv320B0Span4p72_0_8_valid⟩,leaf_adv320B0Span4p72_0_9_valid⟩,leaf_adv320B0Span4p72_0_10_valid⟩

theorem middlePrimal_replay_adv320B0Span4p72_0 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(129/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span4p72_0.orders model_adv320B0Span4p72_0.signs := by
    simpa only [model_adv320B0Span4p72_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span4p72_0.orders model_adv320B0Span4p72_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span4p72_0.orders model_adv320B0Span4p72_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span4p72_0.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span4p72_0_0_valid
    · exact cap_adv320B0Span4p72_0_1_valid
    · exact cap_adv320B0Span4p72_0_2_valid
    · exact cap_adv320B0Span4p72_0_3_valid
    · exact cap_adv320B0Span4p72_0_4_valid
    · exact cap_adv320B0Span4p72_0_5_valid
    · exact cap_adv320B0Span4p72_0_6_valid
    · exact cap_adv320B0Span4p72_0_7_valid
    · exact cap_adv320B0Span4p72_0_8_valid
    · exact cap_adv320B0Span4p72_0_9_valid
    · exact cap_adv320B0Span4p72_0_10_valid
    · exact cap_adv320B0Span4p72_0_11_valid
  have hExtra : model_adv320B0Span4p72_0.extra.eval (chartPoint p X)≤model_adv320B0Span4p72_0.extra.bound := by
    simp only [model_adv320B0Span4p72_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span4p72_0.signs i (model_adv320B0Span4p72_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span4p72_0 p (16/5 : ℝ) (129/40:ℚ) (129/89:ℚ) supportGridAdverse375BLower320B0Span4N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span4N64,support_adv320B0Span4p72_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span4p72_0 valid_adv320B0Span4p72_0
private def cap_adv320B0Span4p72_1_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(322003/100000000:ℚ),(322003/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p72_1_1_valid : cap_adv320B0Span4p72_1_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p72_1_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p72_1_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(19474990069/19531250000:ℚ),(160859/50000000:ℚ),(262641/10000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p72_1_2_valid : cap_adv320B0Span4p72_1_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p72_1_2) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p72_1_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(19474990069/19531250000:ℚ),(262641/10000000:ℚ),(160859/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p72_1_3_valid : cap_adv320B0Span4p72_1_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p72_1_3) (p:=(16/5:ℚ)) (caps:=![⟨(6442909721/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p72_1_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(322003/100000000:ℚ),(1474207/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p72_1_4_valid : cap_adv320B0Span4p72_1_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p72_1_4) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p72_1_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1474207/100000000:ℚ),(322003/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p72_1_5_valid : cap_adv320B0Span4p72_1_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p72_1_5) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p72_1_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(19474990069/19531250000:ℚ),(262641/10000000:ℚ),(147291/10000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p72_1_6_valid : cap_adv320B0Span4p72_1_6.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p72_1_6) (p:=(16/5:ℚ)) (caps:=![⟨(6442909721/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p72_1_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(19474990069/19531250000:ℚ),(147291/10000000:ℚ),(262641/10000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p72_1_7_valid : cap_adv320B0Span4p72_1_7.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p72_1_7) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p72_1_17 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(3066149/50000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p72_1_17_valid : cap_adv320B0Span4p72_1_17.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p72_1_17) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p72_1_18 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p72_1_18_valid : cap_adv320B0Span4p72_1_18.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p72_1_18) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p72_1_19 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(831530256883/1250000000000:ℚ),(9956093/25000000:ℚ),(9956093/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p72_1_19_valid : cap_adv320B0Span4p72_1_19.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p72_1_19) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p72_1_21 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(897194994383/1250000000000:ℚ),(14659007/50000000:ℚ),(9956093/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p72_1_21_valid : cap_adv320B0Span4p72_1_21.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p72_1_21) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p72_1_22 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6309683571857/10000000000000:ℚ),(50330731/100000000:ℚ),(3207853/12500000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p72_1_22_valid : cap_adv320B0Span4p72_1_22.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p72_1_22) (p:=(16/5:ℚ)) (caps:=![⟨(995717297069/2500000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(995717297069/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(995717297069/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p72_1_23 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2600967425097/5000000000000:ℚ),(45381769/100000000:ℚ),(45381769/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p72_1_23_valid : cap_adv320B0Span4p72_1_23.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p72_1_23) (p:=(16/5:ℚ)) (caps:=![⟨(995717297069/2500000000000:ℚ),(995717297069/2500000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(995717297069/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p72_1_24 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4118775260887/5000000000000:ℚ),(10452569/25000000:ℚ),(137369/10000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p72_1_24_valid : cap_adv320B0Span4p72_1_24.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p72_1_24) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p72_1_25 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(581670991047/1000000000000:ℚ),(50330731/100000000:ℚ),(35522297/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p72_1_25_valid : cap_adv320B0Span4p72_1_25.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p72_1_25) (p:=(16/5:ℚ)) (caps:=![⟨(995717297069/2500000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p72_1_26 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2002757898077/2500000000000:ℚ),(20791023/50000000:ℚ),(10890907/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p72_1_26_valid : cap_adv320B0Span4p72_1_26.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p72_1_26) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span4p72_1 : ChartReplay 64 203 27 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span4N64 (by decide) (129/89:ℚ) 143921039519146327338206058746452997849706575796724467288884976175866092323419859502922241015001384319239913793336751026884588194842350864128013682108987225906334815502691191031562325465768457849782215471402615376507116797704644294091538584256624381241991404859151692462396523592811604859732920095905910263800140817698902721180919119313715419477353253104857055676840362942316339005633339641894642805273013697111956015429481308142059499220958474223548653215424887866964933539101736761691479277329173240102940491333627710037924231945159021510038816125733965384925271126877482087446820747435264291875173434521348198160748317343889584574202176936058939083228423183246526638130207459143882028157671329274023260335174233742317127238041587062204154109129239828772382656345253343422824014549202628754777637131819797800105975453836301699194755305984438599812827823472490475904112337969838046241663906331462946735386722836042699244767187166467044533378145403487775897262256345763065214461104453368856916760442957467425470112211187414561062911286321366871803864896721404897079823953215518866929828015671672552619183153354468795993488922543839422124477580749997674234747347210266056592539441649276538661247081597460977828570129633865135018022002049495046585777406789324785559943575065961354043750933960667841546706025584766785687639109473740192663272227766489958941889461232825865748908449405261036667337218534593078027139179722427092596088105385732945210061223300787284910328725214760830564086084979710751340033536678347030300044127466917668515315243628002516454061416399821557707914071512106443057055065522107884656180404716494194620886673382269539604709727813718029205385854434136505584094615778174835126948678643645001527977139821015500174559332870754114559977614110055635188099235533851020589043565435449368927213932401333289445738389990333603003721510216272665384250280583126171453949591492144766545569311326677809509544905669912532175929562274669840271339049784834765440491919487860228918343543752072149454381143643581313183073437449641332731779911058167910198707800049902993372168261670252751971109907609838207004134199996645911715196679311784982099289328119864437741999390939651912083335954800584234661614112514043439757868322235057781875160669916919968019737631970046138093678308124842321772419862436970335202586209147122974559650381675288974303746476764323798182714137722827443991829133957597348417893260289431564273897608656539069390593936720661130315900354094104296886271804557809319000633502989426290258768928176145668817731350001003516422170490362254940605491074662271594450856226976126351193562528461019332491704640330447990578138891015631252713468613154593065595238330605104863535086545724173887746589013511345283794025048011298072978019712796654064745462459538601351857614201228395153598666325457483542619444211320943465829910702047039465927463154470850116968967970157699644057957425216870185397382725038786581027344335917145351878951873921554702464574396339916711217860717898711735712704543016627826815625613130805577250172756817704346790820908553608900605975859117560102390803807218053407479542309504376070709288303321447692993449046158302433926677587633251010137861844848026870198403588393462284362131547090722274716862634775759767620093608549013625551620515026706837458947557177828605971914937638331181491363533785121502354415916649309762384645971478618884752895033962094086719317409630388369196471998554619936081758095433955258868021532541204663155835508713094092856331899746733027089809793696350429790249554600840196827066732513038781175741483523765699634830855499790705560254157393713049755282123403409843465225326825154919088260036027693715296334377030520848469528721960018424610343123639362950963774179230495371111105216240283423973778124975195364143217105429651082171226863755995011125802701655820606315623253803992495927854435497596978574250456255338648353799862526448179184862102039028058677003165826470618154076222049298323826011398858162709228241850008322275409260060595679402824625392728743681427256165783538283051528268176886943454942347677919164169682779079096630026844599010950597231493972521125148141562014408062553302708725144418401790152200334956562720110484604430163602124014052838389207593284639803783234902222683521235031675825744641353827333716402283761651081868987782431018446616156825469516994679923286748612429400975547688208316276521645445293970131843265052373946330040507877387004368874206978614352758269469914000242721951066597395376094560462687462528461454928201926756774898605954150319225370764899888717043672750816028658560307490803763596121026461078224244915079337804998358673250046522310569201396431720004343386221232113436613186124954059939743439097675114085158704548008883266075058800463306468617038178091996068989797920929097948615396657529598448071629943491467371597663483297023888966962434209886548227361072050840982236015722991029111146923101182834623197891307324419335262728636986166738291451996182757459517637670411242544265082478207458546222379677075573356513594826076090094277902890838538952278038259132087048628559096374758169462548755535407598184059546338127000668031113561935837800996699985229816558860321674599901359523086142255710756232565195584559778078394060758452012180202494192120538900360384700 j.val
  caps := ![cap_adv320B0Span4p72_0_0,cap_adv320B0Span4p72_1_1,cap_adv320B0Span4p72_1_2,cap_adv320B0Span4p72_1_3,cap_adv320B0Span4p72_1_4,cap_adv320B0Span4p72_1_5,cap_adv320B0Span4p72_1_6,cap_adv320B0Span4p72_1_7,cap_adv320B0Span4p72_0_1,cap_adv320B0Span4p72_0_3,cap_adv320B0Span4p72_0_2,cap_adv320B0Span4p72_0_5,cap_adv320B0Span4p72_0_4,cap_adv320B0Span4p72_0_7,cap_adv320B0Span4p72_0_6,cap_adv320B0Span4p72_0_8,cap_adv320B0Span4p72_0_9,cap_adv320B0Span4p72_1_17,cap_adv320B0Span4p72_1_18,cap_adv320B0Span4p72_1_19,cap_adv320B0Span4p72_0_10,cap_adv320B0Span4p72_1_21,cap_adv320B0Span4p72_1_22,cap_adv320B0Span4p72_1_23,cap_adv320B0Span4p72_1_24,cap_adv320B0Span4p72_1_25,cap_adv320B0Span4p72_1_26]
  extra := asRow 0 0

private def leaf_adv320B0Span4p72_1_0 : ReplayLeaf 203 27 := (decodeReplayLeaf 16 3453648847528395650761144268941965834931656799279269436844977322378956630900271575836666779454379265388396898519423507360042936921255329921857359435979398320884950663354685262059676904196730869232343967816523677024180536735158130503220550525919360 (-7955598744834273/2000000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_1_1 : ReplayLeaf 203 27 := (decodeReplayLeaf 16 3447345203618568459989692389779194030013420440487308636929146787423527681603479754709069567960935779905679025942373416916615553951221140562267746503862339938783689698816607588282365257560798389015739921323443535463080997314727654867669968773316736 (-992634774320814981/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_1_2 : ReplayLeaf 203 27 := (decodeReplayLeaf 16 3453004081789053438424709794799069744501433986169968871450775547817088101786739669433192136783276121911240700696688367465162645169228651682660719614642388346686991413213521847463181251960462965280487197974154298311338586747986009291116298424561794 (-994264206214787069637/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_1_3 : ReplayLeaf 203 27 := (decodeReplayLeaf 16 3451414698036341580176655634473922374154910458599543906366366068387554346574747892271754344564589657490183598464217012607745741760672787327676361891157373375638076163615984008849785925839127785336465455494674778125329517032603624444183761581502594 (-496903266586688163939/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_1_4 : ReplayLeaf 203 27 := (decodeReplayLeaf 16 3450691635221276477156494159612616221786656747871710850406161932949516974194232847056411733912109062416588515213861042019703966267105117935118472988973503345348681395550367536878134586403553575215238149425665424825193550355172248894253491939950722 (-1987196673161764236579/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_1_5 : ReplayLeaf 203 27 := (decodeReplayLeaf 16 3411068652504427195391366074534602395578479840573148528638084566796158324350989903715083520092391108773371840159753623837796911561587344989661302584607911000052870245835827826801053478371672887880810807087108162488681108692140531956878423157956738 (-982189235763403281/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_1_6 : ReplayLeaf 203 27 := (decodeReplayLeaf 16 3447649249448549234623039809391205867821520856533652083346629652703832061346763545681226319115176825973775582010237925187548562058293181755929504633350897981231002583679047890836024693002970948261172060321930667866833627075735361265752013333921920 (-39708892116776277/10000000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_1_7 : ReplayLeaf 203 27 := (decodeReplayLeaf 16 3445864904414469674982519162858977161757262393711328806562055470736643804595719162130342989108212837494672783063527892580546124041928044823131822119715617253938556189150745883208739563501760189963140626168314773512063637079811459603957568034164864 (-62013033267128091/15625000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_1_8 : ReplayLeaf 203 27 := (decodeReplayLeaf 16 3444595116509770227774651784414089857245465651576450810345165773755737085303612309779319245002290486302689784075226964472658310397423597189791721761785072468917864255111437242321639375318038813328603113735396655597452322781202049791798052073451776 (-1983685813569175520853/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_1_9 : ReplayLeaf 203 27 := (decodeReplayLeaf 16 3233837751748511110826311955012109844809127308185176547205333448896592280616995570533006665879126847966912830081940358303812563847517711089266409141486837942148681582616778346199520452182791648399931990873155157451905225393881277182773374398857344 (-29098657329352179/7812500000000000:ℚ) true)
private def leaf_adv320B0Span4p72_1_10 : ReplayLeaf 203 27 := (decodeReplayLeaf 16 2912190838123695080994212188179226282444770789590905101325699028862924651717963413904075174765129451190179508829061672739493044345174578012591121980047590524813397348953374974212849332130363884017979686394215927018240788927965979324749451516035202 (-52408840987834563/15625000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_1_11 : ReplayLeaf 203 27 := (decodeReplayLeaf 16 3315418355735521315191652332679685009623806282890478590631426457208608104453157897781884061548602384145769924838713709217147616437028372426550762276617459122527412949488109661442928184007132979493124101274706164633538438824503141649702493112897670 (-954647541173128329/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_1_12 : ReplayLeaf 203 27 := (decodeReplayLeaf 16 3416895455241509265883317876357367288152933053345663887887384319124112692923667732988232831245239462355056096746316317480163948743655831830412128007215949614841926476603361165778435152362548253831410004448206382772573777376193758479435076965621890 (-983867015422238553/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_1_13 : ReplayLeaf 203 27 := (decodeReplayLeaf 16 3449926662893622902663538279998945587024635002887069072772879304956116038765696718024922092422787524061336978553568059192100920932139121168406753154512516512488308544343782522695641906892251742822120426608403414584305029727895730440425870305616002 (-993378072238560843/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_1_14 : ReplayLeaf 203 27 := (decodeReplayLeaf 16 3408796630774148877857651575282699991219553484348477956066668299231358658069316321829720703935877573008197732610130443893764771063715537763857467899079184889830582180222361659856704163986987040981391791805036282103214130620240963335282730964598914 (-245383756005378909339/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_1_15 : ReplayLeaf 203 27 := (decodeReplayLeaf 16 3367509587752325594906925252539852150760559546830096207870757631693378370393189107411232599573438887094350883377474778643759724441947279101681928423116235440423434430607780928838884542697107502209653497787897685655048213081360703346097377872216194 (-969646752382516151103/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_1_16 : ReplayLeaf 203 27 := (decodeReplayLeaf 16 3435134402188357417765816290207566767980684799242335081310749178927825770517067079548455621920376643492289782253850157330710562349365679703704624951960274828456248408941077955180847120842383732008982149138126872711282823141611064444478519541518466 (-197823756867440973/50000000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_1_17 : ReplayLeaf 203 27 := (decodeReplayLeaf 16 3366416814793274600342341233890234722029307265194661422280965772503350102312271824906740210862840269271848254501944046847279779705204465916940510224589607501275267113935669119435275284672736587761406546501188816978278637067383744815762442138333314 (-30291628616029419/7812500000000000:ℚ) true)
private def leaf_adv320B0Span4p72_1_18 : ReplayLeaf 203 27 := (decodeReplayLeaf 16 3373185057818099041916527999888327724273291101940889918079499547242402205561588676141312725504648347456923623859302788440193237593955187304089744112366345951569852209677108395744260853610239119899446565000822323031574700091221435281194275633299987 (-242820239244463101/62500000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_1_19 : ReplayLeaf 203 27 := (decodeReplayLeaf 16 3360312013157590945410774804587936670387009059481957032253475234412004395971614794641342664318176506083662931309473689798244262165032533877744827766859739228453932017036888800373497677392135231918313535720311709619771692423039623006966852430266899 (-241893568616783751/62500000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_1_20 : ReplayLeaf 203 27 := (decodeReplayLeaf 16 2803347744564679234590170825122483878442346081867402844594177305599750004416995719020930919230867207134877103314062200693569905248494704315177486220610425808280961288739963802253911652725649644894562359862117684293397836906591842841359005747884162 (-4938407854134621/1250000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_1_21 : ReplayLeaf 203 27 := (decodeReplayLeaf 16 3452609627060258740850479422023690981358848902275954124707498468588291366805196186060858495218531837795661336424332651032520811409568390914727863179044179862290535842280009489438387809721202328697443030563159279604834867619294422011911162543706242 (-9941506180035372651/2500000000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_1_22 : ReplayLeaf 203 27 := (decodeReplayLeaf 16 3434452441431007011301667513554729876474244037947874369233478797989955908228136864511925262784360269013821446789294527202176299330060480433181792381700087079993480437519225780644939990920457834337138347184374496808447579431449759777831920878465154 (-988922397881213703/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_1_23 : ReplayLeaf 203 27 := (decodeReplayLeaf 16 2833674655613358544681119856644641991212481481098656748494412168679972138475780130697595432668823122801298296349189965897540661730240421878528180828524264582256787218624049802077886555480671358655993241002390896231310980176540348657564317090717826 (-1562801392070533371/400000000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_1_24 : ReplayLeaf 203 27 := (decodeReplayLeaf 16 1661855745514771972217615103982372033083834593534485500954548931145010763156258668085750541945067191416385527495773531841597191008327383588242355383359928646811289313656672941770051020013520737495430239114613205361723031593465644547978845114065026 (-495457420665829701537/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_1_25 : ReplayLeaf 203 27 := (decodeReplayLeaf 16 3195528498109596770703974262592193642769921503163971680814392711648995183311628952159498907680085530778655713187545658325051866977097775727169188965290760112342120363847685185698853284730875841129601265329003584662299036829815003326841383410032768 (-19723962511520073/5000000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_1_26 : ReplayLeaf 203 27 := (decodeReplayLeaf 16 2523152021723232979907053975799274353097608684234220675434011296676672886278049832329085066313603424490784199621048589449283119829383372191232645969877589822006491665167331572388060090742673837893616470566719703198775156360230411736895116172865664 (-485043264436288085589/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_1_27 : ReplayLeaf 203 27 := (decodeReplayLeaf 16 1514742885464811768067746937297873426730938997452602619091498552018142720827744392863148983777721627680910449352665372469496175535474376499504883079700395938201496099001319039327656414572270798934583807147114880888111857006096948404936803754606722 (-1961358134210892958383/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_1_28 : ReplayLeaf 203 27 := (decodeReplayLeaf 16 2162011682818244701546881069686312538386965097343722977805838196295635889407585718155030978746198381681245731464141442102930124212103595376423449939381956388202796111258640169593580852703920034217225629370150559844560739230907196333799475548401794 (-30872639674137609657/7812500000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_1_29 : ReplayLeaf 203 27 := (decodeReplayLeaf 16 2761594721940496063943123957046550268361399786737885783321821228734281437358694460397228609899057857657097117480674220901138723856054807890084297060618563010460862028024572906010785896213001194947554117886994325576352938982596313206350153793040514 (-1914174403116402948813/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_1_30 : ReplayLeaf 203 27 := (decodeReplayLeaf 16 2764391537244186995975430065963056697444922970466832341786102076614970825055417104183198288913619706643940416089691122413595747532834920060001572884154623749783182175307091903004447679252546980283400483126991913122295592048291619670180317421568256 (-19692046728341949/5000000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_1_31 : ReplayLeaf 203 27 := (decodeReplayLeaf 16 2587172644123636012496155280325787232531548550051032991605526301634301305722197496327670971263332257294631131740991397626899989029234813290182726506090748807710250806032183945260060208070381851126979097512401095388209054669129775091025462648570112 (-495054908646801459/125000000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_1_32 : ReplayLeaf 203 27 := (decodeReplayLeaf 16 2599845335787981539582409166367008373104948511158229909318867425702898138642297045041424811024444997966130262463927748854992845345933771932961324287805118152861930776200124158383121328216193966544526547812516776727283361490758861375429694678446210 (-987798607650382948299/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_1_33 : ReplayLeaf 203 27 := (decodeReplayLeaf 16 2490673816471215131232658682987526997081232052202814343533736047000985670261982472570954557937680105452689818584339968469647567270402089116905587580702320795391687880160946588898633083884672428784802208690308513836870652623974219478802896238870784 (-982025811812211747/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_1_34 : ReplayLeaf 203 27 := (decodeReplayLeaf 16 628185800313846207032503974406190629011732357153680687790511417778083938974933211022994523368516746055605883288990316725535418147507083738092525720863485228661885280642892706657613530147920968182200633385760730437129196356015664301626585878565120 (-246613837198115675553/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_1_35 : ReplayLeaf 203 27 := (decodeReplayLeaf 16 3276123277837795637868429523274378985355238758248960036498186302635334964469123340248155019471641683758314397958313319871010136653406049544624277010742016512843299704559702250852358422975832021602497243630097232647996565696016099533589804418797698 (-19302949593571443/5000000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_1_36 : ReplayLeaf 203 27 := (decodeReplayLeaf 16 2613666983642360489623436491681620927459247826335025762104275914687279929845739233307452735584410058938650730882637973809925839541287443390310282851285789398110541557178650222546822178354535316194960197960226798531994412023642995293121035299844226 (-991657954658479143/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_1_37 : ReplayLeaf 203 27 := (decodeReplayLeaf 16 3027635422252849837795726083218113917938741530013099046326528439840034673106923996907887302997423281074464216905678153766114460939255896227237588626455228317149269942394391904068325046845681617378021114413476817620631882125865095967345165447778434 (-30858900223268588613/7812500000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_1_38 : ReplayLeaf 203 27 := (decodeReplayLeaf 16 1178906437126827061677067201770332984846889819594647225544053911116663289568647086823801112612123035298429362488433800210295004659653054171277607996651396826504090990843572108692291500403935589636804539500841317008285616136473742318040867162493058 (-1982305959514940327139/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_1_39 : ReplayLeaf 203 27 := (decodeReplayLeaf 16 329413275778642120735138741106110792894364547463541622742744682541691718962549521070146865645065858559632582744694631050438540704563064752913020890982927659715262026681145721764229847666761902410738228778616431618529022466068318610545063383671055 (-12347702990613168423/3125000000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_1_40 : ReplayLeaf 203 27 := (decodeReplayLeaf 16 2587676626198877397516867234225331694271388684598130722497594301214848541062643834504268940575413314625061761546970158030775612710746468683825468229860995591140742125782167200619493981926160332036559873168474797978097539157980470933682678238965890 (-1978845172550066462511/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_1_41 : ReplayLeaf 203 27 := (decodeReplayLeaf 16 2587676626198877397516867234225331694271388684598130723353051917019010144557863510573045445781677764756774182664895717750271770955384091674729084697651904449701629726486532392820097236410549951083689987898336396908015589371528631035788869132595328 (-989422581445613672199/250000000000000000000:ℚ) true)

private def tree_adv320B0Span4p72_1 : ChartTree 203 27 :=
  .split 1 false
    (.split 2 false
      (.split 2 true
        (.split 1 true
          (.split 0 true
            (.split 0 false
              (.split 1 true
                (.split 2 false
                  (.split 1 false
                    (.split 2 true
                      (.split 1 true
                        (.split 2 false
                          (.split 1 false
                            (.split 2 true
                              (.leaf leaf_adv320B0Span4p72_1_0)
                              (.leaf leaf_adv320B0Span4p72_1_1))
                            (.leaf leaf_adv320B0Span4p72_1_2))
                          (.leaf leaf_adv320B0Span4p72_1_3))
                        (.leaf leaf_adv320B0Span4p72_1_4))
                      (.leaf leaf_adv320B0Span4p72_1_5))
                    (.leaf leaf_adv320B0Span4p72_1_6))
                  (.leaf leaf_adv320B0Span4p72_1_7))
                (.leaf leaf_adv320B0Span4p72_1_8))
              (.leaf leaf_adv320B0Span4p72_1_9))
            (.leaf leaf_adv320B0Span4p72_1_10))
          (.leaf leaf_adv320B0Span4p72_1_11))
        (.leaf leaf_adv320B0Span4p72_1_12))
      (.split 2 true
        (.leaf leaf_adv320B0Span4p72_1_13)
        (.split 1 true
          (.leaf leaf_adv320B0Span4p72_1_14)
          (.leaf leaf_adv320B0Span4p72_1_15))))
    (.split 2 false
      (.split 1 true
        (.split 2 true
          (.leaf leaf_adv320B0Span4p72_1_16)
          (.leaf leaf_adv320B0Span4p72_1_17))
        (.split 2 true
          (.leaf leaf_adv320B0Span4p72_1_18)
          (.leaf leaf_adv320B0Span4p72_1_19)))
      (.split 2 true
        (.split 1 true
          (.leaf leaf_adv320B0Span4p72_1_20)
          (.leaf leaf_adv320B0Span4p72_1_21))
        (.split 1 true
          (.split 0 true
            (.split 0 false
              (.split 2 false
                (.leaf leaf_adv320B0Span4p72_1_22)
                (.split 2 true
                  (.leaf leaf_adv320B0Span4p72_1_23)
                  (.leaf leaf_adv320B0Span4p72_1_24)))
              (.split 2 false
                (.leaf leaf_adv320B0Span4p72_1_25)
                (.split 1 true
                  (.leaf leaf_adv320B0Span4p72_1_26)
                  (.split 2 true
                    (.leaf leaf_adv320B0Span4p72_1_27)
                    (.leaf leaf_adv320B0Span4p72_1_28)))))
            (.leaf leaf_adv320B0Span4p72_1_29))
          (.split 0 true
            (.split 0 false
              (.split 2 false
                (.split 1 false
                  (.leaf leaf_adv320B0Span4p72_1_30)
                  (.leaf leaf_adv320B0Span4p72_1_31))
                (.split 1 false
                  (.leaf leaf_adv320B0Span4p72_1_32)
                  (.split 2 true
                    (.leaf leaf_adv320B0Span4p72_1_33)
                    (.leaf leaf_adv320B0Span4p72_1_34))))
              (.split 2 false
                (.split 1 false
                  (.leaf leaf_adv320B0Span4p72_1_35)
                  (.leaf leaf_adv320B0Span4p72_1_36))
                (.split 1 false
                  (.leaf leaf_adv320B0Span4p72_1_37)
                  (.split 2 true
                    (.leaf leaf_adv320B0Span4p72_1_38)
                    (.leaf leaf_adv320B0Span4p72_1_39)))))
            (.split 0 false
              (.leaf leaf_adv320B0Span4p72_1_40)
              (.leaf leaf_adv320B0Span4p72_1_41))))))

private def supportIndex_adv320B0Span4p72_1 {n : ℕ} (start : ℕ) (h : start+n≤203)
    (j : Fin n) : Fin 203 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_adv320B0Span4p72_1_through64 : ∀ j : Fin 64, ((model_adv320B0Span4p72_1.support (supportIndex_adv320B0Span4p72_1 0 (by decide) j)).witness).Valid supportGridAdverse375BLower320B0Span4N64 (129/89:ℚ) := by
  decide +kernel

private theorem support_adv320B0Span4p72_1_through128 : ∀ j : Fin 64, ((model_adv320B0Span4p72_1.support (supportIndex_adv320B0Span4p72_1 64 (by decide) j)).witness).Valid supportGridAdverse375BLower320B0Span4N64 (129/89:ℚ) := by
  decide +kernel

private theorem support_adv320B0Span4p72_1_through192 : ∀ j : Fin 64, ((model_adv320B0Span4p72_1.support (supportIndex_adv320B0Span4p72_1 128 (by decide) j)).witness).Valid supportGridAdverse375BLower320B0Span4N64 (129/89:ℚ) := by
  decide +kernel

private theorem support_adv320B0Span4p72_1_through203 : ∀ j : Fin 11, ((model_adv320B0Span4p72_1.support (supportIndex_adv320B0Span4p72_1 192 (by decide) j)).witness).Valid supportGridAdverse375BLower320B0Span4N64 (129/89:ℚ) := by
  decide +kernel

private theorem support_adv320B0Span4p72_1 : ∀ j, ((model_adv320B0Span4p72_1.support j).witness).Valid supportGridAdverse375BLower320B0Span4N64 (129/89:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_adv320B0Span4p72_1 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_adv320B0Span4p72_1_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_adv320B0Span4p72_1 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_adv320B0Span4p72_1_through128 a
    rwa [hEq] at hValid
  by_cases ht192 : j.val<192
  · let a : Fin 64 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_adv320B0Span4p72_1 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_adv320B0Span4p72_1_through192 a
    rwa [hEq] at hValid
  by_cases ht203 : j.val<203
  · let a : Fin 11 := ⟨j.val-192,by omega⟩
    have hEq : supportIndex_adv320B0Span4p72_1 192 (by decide) a=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have hValid := support_adv320B0Span4p72_1_through203 a
    rwa [hEq] at hValid
  omega

private theorem leaf_adv320B0Span4p72_1_0_valid : leaf_adv320B0Span4p72_1_0.Valid model_adv320B0Span4p72_1 (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_1) (R:=((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) leaf_adv320B0Span4p72_1_0 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_1_1_valid : leaf_adv320B0Span4p72_1_1.Valid model_adv320B0Span4p72_1 (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_1) (R:=((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_adv320B0Span4p72_1_1 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_1_2_valid : leaf_adv320B0Span4p72_1_2.Valid model_adv320B0Span4p72_1 ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_1) (R:=(((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv320B0Span4p72_1_2 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_1_3_valid : leaf_adv320B0Span4p72_1_3.Valid model_adv320B0Span4p72_1 (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_1) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv320B0Span4p72_1_3 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_1_4_valid : leaf_adv320B0Span4p72_1_4.Valid model_adv320B0Span4p72_1 ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_1) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_adv320B0Span4p72_1_4 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_1_5_valid : leaf_adv320B0Span4p72_1_5.Valid model_adv320B0Span4p72_1 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_1) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_adv320B0Span4p72_1_5 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_1_6_valid : leaf_adv320B0Span4p72_1_6.Valid model_adv320B0Span4p72_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv320B0Span4p72_1_6 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_1_7_valid : leaf_adv320B0Span4p72_1_7.Valid model_adv320B0Span4p72_1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_adv320B0Span4p72_1_7 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_1_8_valid : leaf_adv320B0Span4p72_1_8.Valid model_adv320B0Span4p72_1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true true) leaf_adv320B0Span4p72_1_8 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_1_9_valid : leaf_adv320B0Span4p72_1_9.Valid model_adv320B0Span4p72_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true) leaf_adv320B0Span4p72_1_9 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_1_10_valid : leaf_adv320B0Span4p72_1_10.Valid model_adv320B0Span4p72_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) leaf_adv320B0Span4p72_1_10 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_1_11_valid : leaf_adv320B0Span4p72_1_11.Valid model_adv320B0Span4p72_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true true) leaf_adv320B0Span4p72_1_11 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_1_12_valid : leaf_adv320B0Span4p72_1_12.Valid model_adv320B0Span4p72_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true true) leaf_adv320B0Span4p72_1_12 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_1_13_valid : leaf_adv320B0Span4p72_1_13.Valid model_adv320B0Span4p72_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false) leaf_adv320B0Span4p72_1_13 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_1_14_valid : leaf_adv320B0Span4p72_1_14.Valid model_adv320B0Span4p72_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) leaf_adv320B0Span4p72_1_14 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_1_15_valid : leaf_adv320B0Span4p72_1_15.Valid model_adv320B0Span4p72_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) leaf_adv320B0Span4p72_1_15 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_1_16_valid : leaf_adv320B0Span4p72_1_16.Valid model_adv320B0Span4p72_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true false) leaf_adv320B0Span4p72_1_16 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_1_17_valid : leaf_adv320B0Span4p72_1_17.Valid model_adv320B0Span4p72_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv320B0Span4p72_1_17 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_1_18_valid : leaf_adv320B0Span4p72_1_18.Valid model_adv320B0Span4p72_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) leaf_adv320B0Span4p72_1_18 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_1_19_valid : leaf_adv320B0Span4p72_1_19.Valid model_adv320B0Span4p72_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) leaf_adv320B0Span4p72_1_19 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_1_20_valid : leaf_adv320B0Span4p72_1_20.Valid model_adv320B0Span4p72_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false) leaf_adv320B0Span4p72_1_20 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_1_21_valid : leaf_adv320B0Span4p72_1_21.Valid model_adv320B0Span4p72_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true) leaf_adv320B0Span4p72_1_21 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_1_22_valid : leaf_adv320B0Span4p72_1_22.Valid model_adv320B0Span4p72_1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false) leaf_adv320B0Span4p72_1_22 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_1_23_valid : leaf_adv320B0Span4p72_1_23.Valid model_adv320B0Span4p72_1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 2 true false) leaf_adv320B0Span4p72_1_23 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_1_24_valid : leaf_adv320B0Span4p72_1_24.Valid model_adv320B0Span4p72_1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 2 true true) leaf_adv320B0Span4p72_1_24 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_1_25_valid : leaf_adv320B0Span4p72_1_25.Valid model_adv320B0Span4p72_1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 2 false false) leaf_adv320B0Span4p72_1_25 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_1_26_valid : leaf_adv320B0Span4p72_1_26.Valid model_adv320B0Span4p72_1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 true false) leaf_adv320B0Span4p72_1_26 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_1_27_valid : leaf_adv320B0Span4p72_1_27.Valid model_adv320B0Span4p72_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false) leaf_adv320B0Span4p72_1_27 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_1_28_valid : leaf_adv320B0Span4p72_1_28.Valid model_adv320B0Span4p72_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true) leaf_adv320B0Span4p72_1_28 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_1_29_valid : leaf_adv320B0Span4p72_1_29.Valid model_adv320B0Span4p72_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true true) leaf_adv320B0Span4p72_1_29 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_1_30_valid : leaf_adv320B0Span4p72_1_30.Valid model_adv320B0Span4p72_1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false) leaf_adv320B0Span4p72_1_30 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_1_31_valid : leaf_adv320B0Span4p72_1_31.Valid model_adv320B0Span4p72_1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_adv320B0Span4p72_1_31 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_1_32_valid : leaf_adv320B0Span4p72_1_32.Valid model_adv320B0Span4p72_1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) leaf_adv320B0Span4p72_1_32 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_1_33_valid : leaf_adv320B0Span4p72_1_33.Valid model_adv320B0Span4p72_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 2 true false) leaf_adv320B0Span4p72_1_33 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_1_34_valid : leaf_adv320B0Span4p72_1_34.Valid model_adv320B0Span4p72_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 2 true true) leaf_adv320B0Span4p72_1_34 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_1_35_valid : leaf_adv320B0Span4p72_1_35.Valid model_adv320B0Span4p72_1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false) leaf_adv320B0Span4p72_1_35 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_1_36_valid : leaf_adv320B0Span4p72_1_36.Valid model_adv320B0Span4p72_1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true) leaf_adv320B0Span4p72_1_36 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_1_37_valid : leaf_adv320B0Span4p72_1_37.Valid model_adv320B0Span4p72_1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false) leaf_adv320B0Span4p72_1_37 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_1_38_valid : leaf_adv320B0Span4p72_1_38.Valid model_adv320B0Span4p72_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 2 true false) leaf_adv320B0Span4p72_1_38 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_1_39_valid : leaf_adv320B0Span4p72_1_39.Valid model_adv320B0Span4p72_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 2 true true) leaf_adv320B0Span4p72_1_39 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_1_40_valid : leaf_adv320B0Span4p72_1_40.Valid model_adv320B0Span4p72_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 0 false false) leaf_adv320B0Span4p72_1_40 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_1_41_valid : leaf_adv320B0Span4p72_1_41.Valid model_adv320B0Span4p72_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 0 false true) leaf_adv320B0Span4p72_1_41 (by decide +kernel)

private theorem valid_adv320B0Span4p72_1 : tree_adv320B0Span4p72_1.Valid model_adv320B0Span4p72_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B0Span4p72_1_0_valid,leaf_adv320B0Span4p72_1_1_valid⟩,leaf_adv320B0Span4p72_1_2_valid⟩,leaf_adv320B0Span4p72_1_3_valid⟩,leaf_adv320B0Span4p72_1_4_valid⟩,leaf_adv320B0Span4p72_1_5_valid⟩,leaf_adv320B0Span4p72_1_6_valid⟩,leaf_adv320B0Span4p72_1_7_valid⟩,leaf_adv320B0Span4p72_1_8_valid⟩,leaf_adv320B0Span4p72_1_9_valid⟩,leaf_adv320B0Span4p72_1_10_valid⟩,leaf_adv320B0Span4p72_1_11_valid⟩,leaf_adv320B0Span4p72_1_12_valid⟩,⟨leaf_adv320B0Span4p72_1_13_valid,⟨leaf_adv320B0Span4p72_1_14_valid,leaf_adv320B0Span4p72_1_15_valid⟩⟩⟩,⟨⟨⟨leaf_adv320B0Span4p72_1_16_valid,leaf_adv320B0Span4p72_1_17_valid⟩,⟨leaf_adv320B0Span4p72_1_18_valid,leaf_adv320B0Span4p72_1_19_valid⟩⟩,⟨⟨leaf_adv320B0Span4p72_1_20_valid,leaf_adv320B0Span4p72_1_21_valid⟩,⟨⟨⟨⟨leaf_adv320B0Span4p72_1_22_valid,⟨leaf_adv320B0Span4p72_1_23_valid,leaf_adv320B0Span4p72_1_24_valid⟩⟩,⟨leaf_adv320B0Span4p72_1_25_valid,⟨leaf_adv320B0Span4p72_1_26_valid,⟨leaf_adv320B0Span4p72_1_27_valid,leaf_adv320B0Span4p72_1_28_valid⟩⟩⟩⟩,leaf_adv320B0Span4p72_1_29_valid⟩,⟨⟨⟨⟨leaf_adv320B0Span4p72_1_30_valid,leaf_adv320B0Span4p72_1_31_valid⟩,⟨leaf_adv320B0Span4p72_1_32_valid,⟨leaf_adv320B0Span4p72_1_33_valid,leaf_adv320B0Span4p72_1_34_valid⟩⟩⟩,⟨⟨leaf_adv320B0Span4p72_1_35_valid,leaf_adv320B0Span4p72_1_36_valid⟩,⟨leaf_adv320B0Span4p72_1_37_valid,⟨leaf_adv320B0Span4p72_1_38_valid,leaf_adv320B0Span4p72_1_39_valid⟩⟩⟩⟩,⟨leaf_adv320B0Span4p72_1_40_valid,leaf_adv320B0Span4p72_1_41_valid⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B0Span4p72_1 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(129/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span4p72_1.orders model_adv320B0Span4p72_1.signs := by
    simpa only [model_adv320B0Span4p72_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span4p72_1.orders model_adv320B0Span4p72_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span4p72_1.orders model_adv320B0Span4p72_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span4p72_1.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span4p72_0_0_valid
    · exact cap_adv320B0Span4p72_1_1_valid
    · exact cap_adv320B0Span4p72_1_2_valid
    · exact cap_adv320B0Span4p72_1_3_valid
    · exact cap_adv320B0Span4p72_1_4_valid
    · exact cap_adv320B0Span4p72_1_5_valid
    · exact cap_adv320B0Span4p72_1_6_valid
    · exact cap_adv320B0Span4p72_1_7_valid
    · exact cap_adv320B0Span4p72_0_1_valid
    · exact cap_adv320B0Span4p72_0_3_valid
    · exact cap_adv320B0Span4p72_0_2_valid
    · exact cap_adv320B0Span4p72_0_5_valid
    · exact cap_adv320B0Span4p72_0_4_valid
    · exact cap_adv320B0Span4p72_0_7_valid
    · exact cap_adv320B0Span4p72_0_6_valid
    · exact cap_adv320B0Span4p72_0_8_valid
    · exact cap_adv320B0Span4p72_0_9_valid
    · exact cap_adv320B0Span4p72_1_17_valid
    · exact cap_adv320B0Span4p72_1_18_valid
    · exact cap_adv320B0Span4p72_1_19_valid
    · exact cap_adv320B0Span4p72_0_10_valid
    · exact cap_adv320B0Span4p72_1_21_valid
    · exact cap_adv320B0Span4p72_1_22_valid
    · exact cap_adv320B0Span4p72_1_23_valid
    · exact cap_adv320B0Span4p72_1_24_valid
    · exact cap_adv320B0Span4p72_1_25_valid
    · exact cap_adv320B0Span4p72_1_26_valid
  have hExtra : model_adv320B0Span4p72_1.extra.eval (chartPoint p X)≤model_adv320B0Span4p72_1.extra.bound := by
    simp only [model_adv320B0Span4p72_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span4p72_1.signs i (model_adv320B0Span4p72_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span4p72_1 p (16/5 : ℝ) (129/40:ℚ) (129/89:ℚ) supportGridAdverse375BLower320B0Span4N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span4N64,support_adv320B0Span4p72_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span4p72_1 valid_adv320B0Span4p72_1
private def model_adv320B0Span4p72_2 : ChartReplay 64 33 6 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span4N64 (by decide) (129/89:ℚ) 52689489378271601318804354270559233779867600341639391782703100407423990290849443462121560818646934989453969571137066322539482010779868246206424170825331459891414496146542675178710880101666413053351720373004703909188828529642275633013688201958700214294427053912752204964158769449249495826519628049046606321540477106339440785527839491879221737386991412430128557376078979944104478286330315577141843289613541890843311751205886558393724863590136896406477421651383708997031101189290217268934460401280284546735525455826454404054613576261358477489492016167670965326391410241669187060947818490615299461250617520519843948558280240086829459257394385069399630659068939412962143783965766515139865287186181744448161611777045532108984266507071144257423299664542501221807555344965100202152254534194176761375353460735492933172511697918294264122405929518744783109536344731 j.val
  caps := ![cap_adv320B0Span4p72_0_0,cap_adv320B0Span4p72_0_4,cap_adv320B0Span4p72_0_6,cap_adv320B0Span4p72_0_8,cap_adv320B0Span4p72_0_9,cap_adv320B0Span4p72_0_10]
  extra := asRow 0 0

private def leaf_adv320B0Span4p72_2_0 : ReplayLeaf 33 6 := (decodeReplayLeaf 16 3453382569748914175507554254217052056970197655692249217898059138566048690273174972417692262369845959557095581063075976179550158953613981995661107782799763154217702399950824802910046551295749429649980404420451870296962019850159298018755607110885632 (-994373166844771696929/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_2_1 : ReplayLeaf 33 6 := (decodeReplayLeaf 16 3391462450035661553388545932576284744915594415308954960495736668347786768831814164984509817705984338464692229601084936691380103466881237626455582256533308849208581947282452527997545844581953743629284250379335524827765231638939826527215800517693696 (-1953087592349526408423/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_2_2 : ReplayLeaf 33 6 := (decodeReplayLeaf 16 3163813676322417662680391157646941362812156149695092190926241071751206464539341161249318281680452095582597603873504099513368180831066269431043591803247464205269599020198630208818608433251982412633297983901560837076367162618176911056661612261744768 (-910994186112953397/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_2_3 : ReplayLeaf 33 6 := (decodeReplayLeaf 16 2963603130827189660028559160364357772953495469221405983142902800629967162745779062251696090513980730496605327229837717652142312338241918314605979510396061101997433632250769675261580130283557394151175561965630035619971997907690990157731759490773122 (-2133363020288803299/625000000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_2_4 : ReplayLeaf 33 6 := (decodeReplayLeaf 16 3113341208996920559502208226322567364889678938195926306261312088551598736816206128082613861588532237006185786671409221750329000362408163098977772230404711324933202781959148985593441871521163910881778856868039165222002890567477992799097364298166400 (-56028816350992816977/15625000000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_2_5 : ReplayLeaf 33 6 := (decodeReplayLeaf 16 2966653434867055160941307839104988528034162293399788549061029323699297925066647558517301359475456579660315637271076209661673098137484659999943288225990952328887699083974846549251249767283820546842816713871482046791078203269648682471694237878120578 (-2669448506029449/781250000000000:ℚ) true)
private def leaf_adv320B0Span4p72_2_6 : ReplayLeaf 33 6 := (decodeReplayLeaf 16 3357718650434897012446920950501173143029950873064695081326345390289031525580628865777967371679696637400403113748296929600648923156790826867948043336168210965267895668539219872600317681627454522308984496403626938061650756212867003801894010521407620 (-966827522532569571/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p72_2_7 : ReplayLeaf 33 6 := (decodeReplayLeaf 16 3349398166581505806304679350995541608946374146076095186436922384574932032516194631098948519479161300565782552586421893055129562913957474698575075359589949055001141638723820865781256523002281945765811296094535144486313480735021991669345341023387782 (-120553965912664023/31250000000000000:ℚ) true)

private def tree_adv320B0Span4p72_2 : ChartTree 33 6 :=
  .split 1 true
    (.split 1 false
      (.split 2 true
        (.split 2 false
          (.split 0 true
            (.split 0 false
              (.split 1 true
                (.leaf leaf_adv320B0Span4p72_2_0)
                (.leaf leaf_adv320B0Span4p72_2_1))
              (.leaf leaf_adv320B0Span4p72_2_2))
            (.leaf leaf_adv320B0Span4p72_2_3))
          (.leaf leaf_adv320B0Span4p72_2_4))
        (.leaf leaf_adv320B0Span4p72_2_5))
      (.leaf leaf_adv320B0Span4p72_2_6))
    (.leaf leaf_adv320B0Span4p72_2_7)

private theorem support_adv320B0Span4p72_2 : ∀ j, ((model_adv320B0Span4p72_2.support j).witness).Valid supportGridAdverse375BLower320B0Span4N64 (129/89:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span4p72_2_0_valid : leaf_adv320B0Span4p72_2_0.Valid model_adv320B0Span4p72_2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false) leaf_adv320B0Span4p72_2_0 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_2_1_valid : leaf_adv320B0Span4p72_2_1.Valid model_adv320B0Span4p72_2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true) leaf_adv320B0Span4p72_2_1 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_2_2_valid : leaf_adv320B0Span4p72_2_2.Valid model_adv320B0Span4p72_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 0 false true) leaf_adv320B0Span4p72_2_2 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_2_3_valid : leaf_adv320B0Span4p72_2_3.Valid model_adv320B0Span4p72_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true true) leaf_adv320B0Span4p72_2_3 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_2_4_valid : leaf_adv320B0Span4p72_2_4.Valid model_adv320B0Span4p72_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_adv320B0Span4p72_2_4 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_2_5_valid : leaf_adv320B0Span4p72_2_5.Valid model_adv320B0Span4p72_2 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true true) leaf_adv320B0Span4p72_2_5 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_2_6_valid : leaf_adv320B0Span4p72_2_6.Valid model_adv320B0Span4p72_2 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_2) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv320B0Span4p72_2_6 (by decide +kernel)
private theorem leaf_adv320B0Span4p72_2_7_valid : leaf_adv320B0Span4p72_2_7.Valid model_adv320B0Span4p72_2 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p72_2) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv320B0Span4p72_2_7 (by decide +kernel)

private theorem valid_adv320B0Span4p72_2 : tree_adv320B0Span4p72_2.Valid model_adv320B0Span4p72_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_adv320B0Span4p72_2_0_valid,leaf_adv320B0Span4p72_2_1_valid⟩,leaf_adv320B0Span4p72_2_2_valid⟩,leaf_adv320B0Span4p72_2_3_valid⟩,leaf_adv320B0Span4p72_2_4_valid⟩,leaf_adv320B0Span4p72_2_5_valid⟩,leaf_adv320B0Span4p72_2_6_valid⟩,leaf_adv320B0Span4p72_2_7_valid⟩

theorem middlePrimal_replay_adv320B0Span4p72_2 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(129/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span4p72_2.orders model_adv320B0Span4p72_2.signs := by
    simpa only [model_adv320B0Span4p72_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span4p72_2.orders model_adv320B0Span4p72_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span4p72_2.orders model_adv320B0Span4p72_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span4p72_2.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span4p72_0_0_valid
    · exact cap_adv320B0Span4p72_0_4_valid
    · exact cap_adv320B0Span4p72_0_6_valid
    · exact cap_adv320B0Span4p72_0_8_valid
    · exact cap_adv320B0Span4p72_0_9_valid
    · exact cap_adv320B0Span4p72_0_10_valid
  have hExtra : model_adv320B0Span4p72_2.extra.eval (chartPoint p X)≤model_adv320B0Span4p72_2.extra.bound := by
    simp only [model_adv320B0Span4p72_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span4p72_2.signs i (model_adv320B0Span4p72_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span4p72_2 p (16/5 : ℝ) (129/40:ℚ) (129/89:ℚ) supportGridAdverse375BLower320B0Span4N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span4N64,support_adv320B0Span4p72_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span4p72_2 valid_adv320B0Span4p72_2
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (16/5 : ℝ)≤p) (hb : p≤(129/40 : ℝ))
    (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 3 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,true,false]],![![true,true,true],![true,false,false],![true,false,false]],![![true,true,true],![true,false,false],![false,true,false]]]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span4p72_0 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span4p72_1 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span4p72_2 p ha hb X h

#print axioms solution
