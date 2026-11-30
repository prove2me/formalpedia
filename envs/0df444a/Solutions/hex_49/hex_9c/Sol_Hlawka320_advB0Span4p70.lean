-- Prove2me | solution 1 for Hlawka320.advB0Span4p70
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T13:40:20.874482+00:00
-- url     : https://prove2.me/submissions/97093bd4-65c4-498c-9912-fc4ab0654a18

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
private def cap_adv320B0Span4p70_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(1474207/100000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p70_0_0_valid : cap_adv320B0Span4p70_0_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p70_0_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p70_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(1474207/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p70_0_1_valid : cap_adv320B0Span4p70_0_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p70_0_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p70_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p70_0_2_valid : cap_adv320B0Span4p70_0_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p70_0_2) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p70_0_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4872823010887/5000000000000:ℚ),(5824183/50000000:ℚ),(1627757/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p70_0_3_valid : cap_adv320B0Span4p70_0_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p70_0_3) (p:=(16/5:ℚ)) (caps:=![⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p70_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4872823010887/5000000000000:ℚ),(1627757/25000000:ℚ),(5824183/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p70_0_4_valid : cap_adv320B0Span4p70_0_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p70_0_4) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p70_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(3066149/50000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p70_0_5_valid : cap_adv320B0Span4p70_0_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p70_0_5) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p70_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(10452569/25000000:ℚ),(4595667/20000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p70_0_6_valid : cap_adv320B0Span4p70_0_6.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p70_0_6) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p70_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(39062500081/39062500000:ℚ),(24185781/100000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p70_0_7_valid : cap_adv320B0Span4p70_0_7.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p70_0_7) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p70_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p70_0_8_valid : cap_adv320B0Span4p70_0_8.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p70_0_8) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p70_0_9 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(10452569/25000000:ℚ),(3066149/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p70_0_9_valid : cap_adv320B0Span4p70_0_9.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p70_0_9) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p70_0_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(24185781/100000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p70_0_10_valid : cap_adv320B0Span4p70_0_10.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p70_0_10) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p70_0_11 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(4595667/20000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p70_0_11_valid : cap_adv320B0Span4p70_0_11.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p70_0_11) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span4p70_0 : ChartReplay 64 46 12 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span4N64 (by decide) (129/89:ℚ) 399287702933482845307117295477501244761152670458599743419056581710682193014778020972229112641118567692625321567437187422152077489753918976771028066508378133859788300699790649371282048989738317218905488989602532860099113750362998674452627643477955847512581779884650102298226555229744964774384561045095357450684200865465036570962439347653636629812369101645887642864186877665572137884923661613523900733898016124848091099694407417309448782551713988953085000254978143374611269051542266122202891984185347167778431427681688835485847749008452168302910283110346363559011560738440344231460890490316177599127572096023080923326137540777148499702804801291824621978615484820879398985668632454319525508678349571077648961943994133725337984992735946927426869891749411501954691267319560712561361740939514741967876289052085107175564548935645714520054558419036784168280831687466361974933885551712641517581366482391495609669575949156380890759317861061002762186857120128765895948115084298471720661104105822622015114643251914688591156638781540837014567852765165081797440795075651287455745651418822219813898018263948005359528344674472242057717712202899763226478016526870917230572993467202529608030329887134882549852 j.val
  caps := ![cap_adv320B0Span4p70_0_0,cap_adv320B0Span4p70_0_1,cap_adv320B0Span4p70_0_2,cap_adv320B0Span4p70_0_3,cap_adv320B0Span4p70_0_4,cap_adv320B0Span4p70_0_5,cap_adv320B0Span4p70_0_6,cap_adv320B0Span4p70_0_7,cap_adv320B0Span4p70_0_8,cap_adv320B0Span4p70_0_9,cap_adv320B0Span4p70_0_10,cap_adv320B0Span4p70_0_11]
  extra := asRow 0 0

private def leaf_adv320B0Span4p70_0_0 : ReplayLeaf 46 12 := (decodeReplayLeaf 16 3451973560995997464578651521015210166242864886597160765324299485870989274141013775249621510052133495912905375540264386583577342767218591375002995771976997502074476342693276229923935725873389889526041717960522296720684701527172496656991115530666240 (-993967466613350703/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p70_0_1 : ReplayLeaf 46 12 := (decodeReplayLeaf 16 3387303119751564756244150461655447836036126246720883566147315180859336359811865787828191792954783605191774404798448713512450792266843136352546923067557151587301585489046614583154539127132308319180498828393991844058558852472546162904421414135943296 (-487673074014560431599/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p70_0_2 : ReplayLeaf 46 12 := (decodeReplayLeaf 16 3371446737711765104228312825947969249429718047144126275566394336935397996786711023352524452048509953511009263565366298350792220684278824758211360312570854104077462600579009026885041868448740736332536103591867480100767869638432589872029245788324098 (-9707804271245187/2500000000000000:ℚ) true)
private def leaf_adv320B0Span4p70_0_3 : ReplayLeaf 46 12 := (decodeReplayLeaf 16 2902524040481215803143093026602625190499076905094216654317947447667978788434163955272953907395545112948916823514573870350731826841324349333038420960700332640898804192169831018116025932674091184921979782025388904358838106285830827482229838002716930 (-33430320308437149/10000000000000000:ℚ) true)
private def leaf_adv320B0Span4p70_0_4 : ReplayLeaf 46 12 := (decodeReplayLeaf 16 3097077296668772981542507977333107853478772530271210731293781958486351845300151590912521094049794899028223475870705504655752912459481087102002104257413544911031928880523003828542275582748546818094930284978729234507537010331265219651118202841809024 (-891778005837041739/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p70_0_5 : ReplayLeaf 46 12 := (decodeReplayLeaf 16 3259660653470162313834140932081650655435545041943316700580421238634884847390749849257473463138760634364293331611412232016474738561738089567404715192813006140419458746782756504409335106869465764084546184790578616394144509390005455087013298081906818 (-58662033958247913/15625000000000000:ℚ) true)
private def leaf_adv320B0Span4p70_0_6 : ReplayLeaf 46 12 := (decodeReplayLeaf 16 3398243794666969477459829393456958879101043747198767822386225809446872301308357057988348425017409227978570435572178683149725106457664844994797792006716642045180926990372612855534780231327907028677355735498746492573775713827312321193445256944353544 (-978496414172709297/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p70_0_7 : ReplayLeaf 46 12 := (decodeReplayLeaf 16 3437826404640181478101404393022352219759035451922239277779544259381405473388740236144552454443346176517506382793064299106040697677541759509510742492854986015460436073768166113356558420841165981369657165859293498056394618321588779626195964205760774 (-247473475251189012681/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span4p70_0_8 : ReplayLeaf 46 12 := (decodeReplayLeaf 16 3415544557192498135910531021671138715547188953970190034047206730110210802955115393682650223997712644067127602360514193950613535622273605987439015866224457686374702306096564374033805612460438951347854774938784094006477032563318898318810714552860938 (-61467377217495812187/15625000000000000000:ℚ) true)
private def leaf_adv320B0Span4p70_0_9 : ReplayLeaf 46 12 := (decodeReplayLeaf 16 3431241141308291216087077066397530357293073235502600323767261799319488551025776469177697620870732864101257255905095572313123560619761114963081684072965057065398406469180071623327886521153429097473668893660663052752790589792719155361524320478867723 (-1975995473078841401841/500000000000000000000:ℚ) true)

private def tree_adv320B0Span4p70_0 : ChartTree 46 12 :=
  .split 1 true
    (.split 0 false
      (.split 1 false
        (.split 0 true
          (.split 2 false
            (.split 2 true
              (.split 1 true
                (.split 0 false
                  (.leaf leaf_adv320B0Span4p70_0_0)
                  (.leaf leaf_adv320B0Span4p70_0_1))
                (.leaf leaf_adv320B0Span4p70_0_2))
              (.leaf leaf_adv320B0Span4p70_0_3))
            (.leaf leaf_adv320B0Span4p70_0_4))
          (.leaf leaf_adv320B0Span4p70_0_5))
        (.leaf leaf_adv320B0Span4p70_0_6))
      (.leaf leaf_adv320B0Span4p70_0_7))
    (.split 0 true
      (.leaf leaf_adv320B0Span4p70_0_8)
      (.leaf leaf_adv320B0Span4p70_0_9))

private theorem support_adv320B0Span4p70_0 : ∀ j, ((model_adv320B0Span4p70_0.support j).witness).Valid supportGridAdverse375BLower320B0Span4N64 (129/89:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span4p70_0_0_valid : leaf_adv320B0Span4p70_0_0.Valid model_adv320B0Span4p70_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p70_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false) leaf_adv320B0Span4p70_0_0 (by decide +kernel)
private theorem leaf_adv320B0Span4p70_0_1_valid : leaf_adv320B0Span4p70_0_1.Valid model_adv320B0Span4p70_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p70_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true) leaf_adv320B0Span4p70_0_1 (by decide +kernel)
private theorem leaf_adv320B0Span4p70_0_2_valid : leaf_adv320B0Span4p70_0_2.Valid model_adv320B0Span4p70_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p70_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true true) leaf_adv320B0Span4p70_0_2 (by decide +kernel)
private theorem leaf_adv320B0Span4p70_0_3_valid : leaf_adv320B0Span4p70_0_3.Valid model_adv320B0Span4p70_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p70_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true true) leaf_adv320B0Span4p70_0_3 (by decide +kernel)
private theorem leaf_adv320B0Span4p70_0_4_valid : leaf_adv320B0Span4p70_0_4.Valid model_adv320B0Span4p70_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p70_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true) leaf_adv320B0Span4p70_0_4 (by decide +kernel)
private theorem leaf_adv320B0Span4p70_0_5_valid : leaf_adv320B0Span4p70_0_5.Valid model_adv320B0Span4p70_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p70_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_adv320B0Span4p70_0_5 (by decide +kernel)
private theorem leaf_adv320B0Span4p70_0_6_valid : leaf_adv320B0Span4p70_0_6.Valid model_adv320B0Span4p70_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p70_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv320B0Span4p70_0_6 (by decide +kernel)
private theorem leaf_adv320B0Span4p70_0_7_valid : leaf_adv320B0Span4p70_0_7.Valid model_adv320B0Span4p70_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p70_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true) leaf_adv320B0Span4p70_0_7 (by decide +kernel)
private theorem leaf_adv320B0Span4p70_0_8_valid : leaf_adv320B0Span4p70_0_8.Valid model_adv320B0Span4p70_0 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p70_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false) leaf_adv320B0Span4p70_0_8 (by decide +kernel)
private theorem leaf_adv320B0Span4p70_0_9_valid : leaf_adv320B0Span4p70_0_9.Valid model_adv320B0Span4p70_0 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p70_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) leaf_adv320B0Span4p70_0_9 (by decide +kernel)

private theorem valid_adv320B0Span4p70_0 : tree_adv320B0Span4p70_0.Valid model_adv320B0Span4p70_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B0Span4p70_0_0_valid,leaf_adv320B0Span4p70_0_1_valid⟩,leaf_adv320B0Span4p70_0_2_valid⟩,leaf_adv320B0Span4p70_0_3_valid⟩,leaf_adv320B0Span4p70_0_4_valid⟩,leaf_adv320B0Span4p70_0_5_valid⟩,leaf_adv320B0Span4p70_0_6_valid⟩,leaf_adv320B0Span4p70_0_7_valid⟩,⟨leaf_adv320B0Span4p70_0_8_valid,leaf_adv320B0Span4p70_0_9_valid⟩⟩

theorem middlePrimal_replay_adv320B0Span4p70_0 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(129/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span4p70_0.orders model_adv320B0Span4p70_0.signs := by
    simpa only [model_adv320B0Span4p70_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span4p70_0.orders model_adv320B0Span4p70_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span4p70_0.orders model_adv320B0Span4p70_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span4p70_0.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span4p70_0_0_valid
    · exact cap_adv320B0Span4p70_0_1_valid
    · exact cap_adv320B0Span4p70_0_2_valid
    · exact cap_adv320B0Span4p70_0_3_valid
    · exact cap_adv320B0Span4p70_0_4_valid
    · exact cap_adv320B0Span4p70_0_5_valid
    · exact cap_adv320B0Span4p70_0_6_valid
    · exact cap_adv320B0Span4p70_0_7_valid
    · exact cap_adv320B0Span4p70_0_8_valid
    · exact cap_adv320B0Span4p70_0_9_valid
    · exact cap_adv320B0Span4p70_0_10_valid
    · exact cap_adv320B0Span4p70_0_11_valid
  have hExtra : model_adv320B0Span4p70_0.extra.eval (chartPoint p X)≤model_adv320B0Span4p70_0.extra.bound := by
    simp only [model_adv320B0Span4p70_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span4p70_0.signs i (model_adv320B0Span4p70_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span4p70_0 p (16/5 : ℝ) (129/40:ℚ) (129/89:ℚ) supportGridAdverse375BLower320B0Span4N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span4N64,support_adv320B0Span4p70_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span4p70_0 valid_adv320B0Span4p70_0
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (16/5 : ℝ)≤p) (hb : p≤(129/40 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,true],![false,true,true]]]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span4p70_0 p ha hb X h

#print axioms solution
