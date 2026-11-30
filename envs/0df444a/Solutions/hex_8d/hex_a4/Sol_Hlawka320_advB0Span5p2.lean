-- Prove2me | solution 1 for Hlawka320.advB0Span5p2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T13:55:05.275026+00:00
-- url     : https://prove2.me/submissions/89c62d57-2fcd-43a3-a874-8324e43e5bd5

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower320B0Span5N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10226475851839, 10226475851842), (10454505610640, 10454505610643), (10684076151220, 10684076151223),
  (10915174654182, 10915174654185), (11147788594375, 11147788594378), (11381905729965, 11381905729968), (11617514092054, 11617514092057),
  (11854601974822, 11854601974825), (12093157926166, 12093157926169), (12333170738780, 12333170738783), (12574629441684, 12574629441687),
  (12817523292139, 12817523292142), (13061841767953, 13061841767956), (13307574560137, 13307574560140), (13554711565900, 13554711565903),
  (13803242881960, 13803242881963), (14053158798148, 14053158798151), (14304449791305, 14304449791308), (14557106519430, 14557106519433),
  (14811119816092, 14811119816095), (15066480685071, 15066480685074), (15323180295226, 15323180295229), (15581209975580, 15581209975583),
  (15840561210599, 15840561210602), (16101225635668, 16101225635671), (16363195032746, 16363195032749), (16626461326191, 16626461326194),
  (16891016578756, 16891016578759), (17156852987731, 17156852987734), (17423962881236, 17423962881239), (17692338714660, 17692338714663),
  (17961973067225, 17961973067228), (18232858638681, 18232858638684), (18504988246130, 18504988246133), (18778354820949, 18778354820952),
  (19052951405840, 19052951405843), (19328771151976, 19328771151979), (19605807316250, 19605807316253), (19884053258622, 19884053258625),
  (20163502439554, 20163502439557), (20444148417536, 20444148417539), (20725984846694, 20725984846697), (21009005474483, 21009005474486),
  (21293204139446, 21293204139449), (21578574769061, 21578574769064), (21865111377648, 21865111377651), (22152808064349, 22152808064352),
  (22441659011168, 22441659011171), (22731658481081, 22731658481084), (23022800816196, 23022800816199), (23315080435982, 23315080435985),
  (23608491835537, 23608491835540), (23903029583930, 23903029583933), (24198688322572, 24198688322575), (24495462763653, 24495462763656),
  (24793347688615, 24793347688618), (25092337946677, 25092337946680), (25392428453399, 25392428453402), (25693614189292, 25693614189295),
  (25995890198462, 25995890198465), (26299251587302, 26299251587305), (26603693523212, 26603693523215), (26909211233362, 26909211233365),
  (27215800003486, 27215800003489)
]

def supportGridAdverse375BLower320B0Span5N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower320B0Span5N64[i.val]!⟩

theorem supportGridValidAdverse375BLower320B0Span5N64 : supportGridAdverse375BLower320B0Span5N64.Valid (13/9:ℚ) (13/9:ℚ) := by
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
private def cap_adv320B0Span5p2_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p2_0_0_valid : cap_adv320B0Span5p2_0_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p2_0_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p2_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(10452569/25000000:ℚ),(3066149/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p2_0_1_valid : cap_adv320B0Span5p2_0_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p2_0_1) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p2_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(831530256883/1250000000000:ℚ),(9956093/25000000:ℚ),(9956093/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p2_0_2_valid : cap_adv320B0Span5p2_0_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p2_0_2) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p2_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p2_0_3_valid : cap_adv320B0Span5p2_0_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p2_0_3) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p2_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(3066149/50000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p2_0_4_valid : cap_adv320B0Span5p2_0_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p2_0_4) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p2_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(897194994383/1250000000000:ℚ),(14659007/50000000:ℚ),(9956093/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p2_0_5_valid : cap_adv320B0Span5p2_0_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p2_0_5) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p2_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4118775260887/5000000000000:ℚ),(10452569/25000000:ℚ),(137369/10000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p2_0_6_valid : cap_adv320B0Span5p2_0_6.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p2_0_6) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p2_0_7 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(581670991047/1000000000000:ℚ),(50330731/100000000:ℚ),(35522297/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p2_0_7_valid : cap_adv320B0Span5p2_0_7.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p2_0_7) (p:=(16/5:ℚ)) (caps:=![⟨(995717297069/2500000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p2_0_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2002757898077/2500000000000:ℚ),(20791023/50000000:ℚ),(10890907/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p2_0_8_valid : cap_adv320B0Span5p2_0_8.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p2_0_8) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p2_0_9 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6309683571857/10000000000000:ℚ),(50330731/100000000:ℚ),(3207853/12500000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p2_0_9_valid : cap_adv320B0Span5p2_0_9.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p2_0_9) (p:=(16/5:ℚ)) (caps:=![⟨(995717297069/2500000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(995717297069/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(995717297069/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p2_0_10 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2600967425097/5000000000000:ℚ),(45381769/100000000:ℚ),(45381769/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p2_0_10_valid : cap_adv320B0Span5p2_0_10.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p2_0_10) (p:=(16/5:ℚ)) (caps:=![⟨(995717297069/2500000000000:ℚ),(995717297069/2500000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(995717297069/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p2_0 : ChartReplay 64 73 11 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 324139083974528159844700826276690389517732407071899260629459455879027345968487966685025549608959830495580022065667520182441646510773224540480674078144111804259772864019642286628246043116269377728077878631169752545154859608063938610692063355335534290249980186668838948491129624699085751524943020720565132231929108923429909522884385494328855474835364318123401082948944534548413948953272774923275312685126095685915277289129866727862868240709267241417394323721012685004218058124685511667163483135005477555562873719369131694969574640009813322170874104458190445992007937303923201505175683253202255514616622766848057294809328991713080055888832410337629317795391199894333958019271307708983822647005573178327183819402433857447668636148783380077531435038968665833029836075741391865416932303078488350926340178885411807058057871703798285440165547162780677594547943793967381223843872144202762468118720677257013782059936928046557369293932358172729813937601510738233176597193073469395978883667317642358119119206152497794226117154553853032369719489946252434111366523393300169734249999831254880417956991714257600238652696269410474533385264925585649754587701583712350085077090707345460351756074227210392752257995900800445237089510832232363236928753562686088641232708452976813863015351356178428765322632810391330202985335152211210536885851756603018926957294866033166702667147062382022180506595735402314437093753366278258334106964436132881823308697790387497421914598712149766820702359009266848014732414042104164113183572080219927655018626114863544866907036739866177864183030083907521369570498145560794946470784518160474056269513662348429613249174428312139736079656483580430357995273329378162428838999554418573640457347226338784251156788733479001665828349544757825292995341615210778703756908738254586283844660822470300614461823991430689919046973137498852727759319066354529567255558830806399970909894854400717190 j.val
  caps := ![cap_adv320B0Span5p2_0_0,cap_adv320B0Span5p2_0_1,cap_adv320B0Span5p2_0_2,cap_adv320B0Span5p2_0_3,cap_adv320B0Span5p2_0_4,cap_adv320B0Span5p2_0_5,cap_adv320B0Span5p2_0_6,cap_adv320B0Span5p2_0_7,cap_adv320B0Span5p2_0_8,cap_adv320B0Span5p2_0_9,cap_adv320B0Span5p2_0_10]
  extra := asRow 0 0

private def leaf_adv320B0Span5p2_0_0 : ReplayLeaf 73 11 := (decodeReplayLeaf 13 72393891536704855686593172738060171605634778889904356565521367001776330208433642565070302463582005260164512627589449738564374556699037153794056574007975218003951762598896274124895689207490007270006913 (-197724011487196354269/50000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p2_0_1 : ReplayLeaf 73 11 := (decodeReplayLeaf 16 1705309658804899005564061704918526277962120390529579254305500149276866365280099975710805844202602635406221368766865141611864176000906899187726500391146907726603780881717791744424274694283400628827324277805763998037147458745767127662920548969926787 (-966569215844737527597/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p2_0_2 : ReplayLeaf 73 11 := (decodeReplayLeaf 16 780951365411556336125712914979184766610543592923746866210313187838922244456101223480395294934330245447413052577287589312256011760713403862019980629638549261134788222379697429343323589216868332056865027987695878764332651957898610422037373344047362 (-49038809775572440749/12500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p2_0_3 : ReplayLeaf 73 11 := (decodeReplayLeaf 16 789410679409194272662081919099582628018646945670498395591484582091270920627858344633609873214806033371266912226184536824989588767216871148829940208096761210585266442300448286875978718785573286964957871539922715653334156171632979377862380052472066 (-976733052147528553203/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p2_0_4 : ReplayLeaf 73 11 := (decodeReplayLeaf 16 1749223534856237191209716684423651558865742514401744158667628914666723760163394645443671574232987660922771038309152507924179078743911554133352338504293391957120123735014856616340027709700529378042510446290316143445804397690422987544885267921117313 (-966712494318568595313/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p2_0_5 : ReplayLeaf 73 11 := (decodeReplayLeaf 16 997710073397064442703911215115889508680323398000445612667593265300446866155766835911787667434401282869092203518989844454155035965329734253607583245959264292067775339642897126484373433083275916387785217260115163342291744267040453995503339575894145 (-122574750649378873419/31250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p2_0_6 : ReplayLeaf 73 11 := (decodeReplayLeaf 16 923110333535721019601791624925094454340896499861574558481729365291950879223638759163312373054353481180706398098950361443742422048544282588390501711377357834108907743754858874245855331189904557090666671184472725357013425015281537676065348058996865 (-1953500592432351830301/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p2_0_7 : ReplayLeaf 73 11 := (decodeReplayLeaf 11 2803707502860595624920503163048816443733526835530718332669807552602440224860466863995393550837427411813152798196306266397268080019534260152301568828824266762652450750721 (-969663621801011272659/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p2_0_8 : ReplayLeaf 73 11 := (decodeReplayLeaf 16 2042184858766255630877222411774616112706279461833474813666205712815311607897539948219229893149226795282848017878366464295579527917152830456830452383021223594560841886787161625692694690159483544167221743416565049330464584317029888697906470855213187 (-761901685838709/200000000000000:ℚ) true)
private def leaf_adv320B0Span5p2_0_9 : ReplayLeaf 73 11 := (decodeReplayLeaf 16 2489616675714289700041691036264979212515519553739477228416996435062911451710343419025416249524719029774885002865912576824809978736638158211929358809574386932227241589639408616347465851239392135216496120590127963398754389097304433795479616276095107 (-961523582569619889/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p2_0_10 : ReplayLeaf 73 11 := (decodeReplayLeaf 16 1117624753748591691478831298625342840037741674922637546517141506127701110738633307706114035125642112209859604989946618052744301084136716328093306232324355245493463582654935882046959672130280250917543242164825322885112746776808396987435689821536520 (-1956262694748648200853/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p2_0_11 : ReplayLeaf 73 11 := (decodeReplayLeaf 16 2268937305476905205498130636894842685775002759987656321028970187156119780641095519107922895352650541777458253371264403561677031530572419767410605671861873015719090691793393109463335483984077434737729145839870612503181804390197374371897145297920131 (-98670398103156069333/25000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p2_0_12 : ReplayLeaf 73 11 := (decodeReplayLeaf 16 2127711885420275317041986005023438013933541449352013042840961210256313193965533375738929677912734330760669477918672090618145321220192129372131706217177731535715493859408594564119149135752396352491621248836446751011725485152666443892712400511324289 (-952079053975033629/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p2_0_13 : ReplayLeaf 73 11 := (decodeReplayLeaf 16 2331829574809994631749290265214832261752477330622627786819934890769734378319215800724478163311609294647031660139428813017124333657855780832207838094385905841238934940878936382227848955529632336016175645943499190020022858219590922287719501009916033 (-966590027104405071/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p2_0_14 : ReplayLeaf 73 11 := (decodeReplayLeaf 16 1096006477924705047832052310910165484979349815699176944075144988498545561184720335838684679913239894462191332106000020470424025639976520654801378593585995519523350440256211274011106374496860857844837373968382588974316606340139779416086231673966721 (-978135592929259411671/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p2_0_15 : ReplayLeaf 73 11 := (decodeReplayLeaf 16 2396955212227196540894512921266084817810924999605051469316250411811338251079077076586405644334586042258108241511868732359286523071545319741432656083232599597889824820209947407263937846954942449234328657630502712092219868524734652114333635701915777 (-986194778846294430639/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p2_0_16 : ReplayLeaf 73 11 := (decodeReplayLeaf 12 9912865617207578279908237603714639203924440483604803501041571038166458583569449368064864096471509686361735321256585745571720329609920230950216710257285431119523024654209720156774129922 (-98502797266632465531/25000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p2_0_17 : ReplayLeaf 73 11 := (decodeReplayLeaf 16 255394590862488391055829749474231095319378963012676795564969679423236676149638944572949523458134355712883810900455967339342409898064233533717619649627740185257572395573256020369554536062700798351179485186522787791925061465242031442116512185122945 (-989058053862619745613/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p2_0_18 : ReplayLeaf 73 11 := (decodeReplayLeaf 16 714271403411276405172334436908702389974342812090948692617639767129434374890141157446625825003449409942811328923504770909611115496967449311359844750680774529622161546408132676095777805741831489679973402797633823456235292094069557537684770984911111 (-245856684409251371931/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p2_0_19 : ReplayLeaf 73 11 := (decodeReplayLeaf 12 3886728719891930603166964679594338412540526855438773447756611845637035967808864807249209583059975887526933215410914160948484207963601363127012590768544821592304226892246015530360791169 (-986617596745535703/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p2_0_20 : ReplayLeaf 73 11 := (decodeReplayLeaf 13 41641019191360854011441642435547494875088855596466816645666741848091113353417168243167701671591510039670023827566113629517928482508257022258140229632413427379031954202022751367260502635100199501176961 (-1960348360028847615951/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p2_0_21 : ReplayLeaf 73 11 := (decodeReplayLeaf 16 314736012275412310728796286867552285417463467660191276857990037963687179414532004290777616745949673533855302294082431377118520370108327569295600578961672515940509917087647574879236482429091615959216114533512212180578034709905894443383589239288071 (-1589248527395632137/400000000000000000:ℚ) true)
private def leaf_adv320B0Span5p2_0_22 : ReplayLeaf 73 11 := (decodeReplayLeaf 16 377159410796758976161271903384085096206716825113730342989104335002366183194785985078283790534448780892211176884209396447476473146096066933194107127420315228433449654913046419571924320531316791694174145880381606317992930854306515515368644278944005 (-1985649101057810845077/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p2_0_23 : ReplayLeaf 73 11 := (decodeReplayLeaf 12 7836609509275908797370397531827209428953648514005768833083618738522052820921628184301200769282002866823920533429930546230020279991595542640441714282051585538402303839590027597576306817 (-30949551499655138271/7812500000000000000:ℚ) true)

private def tree_adv320B0Span5p2_0 : ChartTree 73 11 :=
  .split 1 false
    (.split 0 false
      (.leaf leaf_adv320B0Span5p2_0_0)
      (.split 0 true
        (.leaf leaf_adv320B0Span5p2_0_1)
        (.split 1 true
          (.leaf leaf_adv320B0Span5p2_0_2)
          (.leaf leaf_adv320B0Span5p2_0_3))))
    (.split 0 false
      (.split 1 true
        (.leaf leaf_adv320B0Span5p2_0_4)
        (.split 0 true
          (.leaf leaf_adv320B0Span5p2_0_5)
          (.leaf leaf_adv320B0Span5p2_0_6)))
      (.split 0 true
        (.split 1 true
          (.leaf leaf_adv320B0Span5p2_0_7)
          (.split 1 false
            (.leaf leaf_adv320B0Span5p2_0_8)
            (.split 0 true
              (.leaf leaf_adv320B0Span5p2_0_9)
              (.split 1 true
                (.leaf leaf_adv320B0Span5p2_0_10)
                (.leaf leaf_adv320B0Span5p2_0_11)))))
        (.split 1 true
          (.split 0 false
            (.leaf leaf_adv320B0Span5p2_0_12)
            (.split 1 true
              (.leaf leaf_adv320B0Span5p2_0_13)
              (.split 0 true
                (.leaf leaf_adv320B0Span5p2_0_14)
                (.leaf leaf_adv320B0Span5p2_0_15))))
          (.split 2 false
            (.leaf leaf_adv320B0Span5p2_0_16)
            (.split 2 true
              (.split 0 false
                (.leaf leaf_adv320B0Span5p2_0_17)
                (.split 1 false
                  (.leaf leaf_adv320B0Span5p2_0_18)
                  (.leaf leaf_adv320B0Span5p2_0_19)))
              (.split 1 false
                (.split 0 false
                  (.leaf leaf_adv320B0Span5p2_0_20)
                  (.leaf leaf_adv320B0Span5p2_0_21))
                (.split 0 false
                  (.leaf leaf_adv320B0Span5p2_0_22)
                  (.leaf leaf_adv320B0Span5p2_0_23))))))))

private theorem support_adv320B0Span5p2_0 : ∀ j, ((model_adv320B0Span5p2_0.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p2_0_0_valid : leaf_adv320B0Span5p2_0_0.Valid model_adv320B0Span5p2_0 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p2_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false) leaf_adv320B0Span5p2_0_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p2_0_1_valid : leaf_adv320B0Span5p2_0_1.Valid model_adv320B0Span5p2_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p2_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false) leaf_adv320B0Span5p2_0_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p2_0_2_valid : leaf_adv320B0Span5p2_0_2.Valid model_adv320B0Span5p2_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p2_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true false) leaf_adv320B0Span5p2_0_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p2_0_3_valid : leaf_adv320B0Span5p2_0_3.Valid model_adv320B0Span5p2_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p2_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true true) leaf_adv320B0Span5p2_0_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p2_0_4_valid : leaf_adv320B0Span5p2_0_4.Valid model_adv320B0Span5p2_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p2_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false) leaf_adv320B0Span5p2_0_4 (by decide +kernel)
private theorem leaf_adv320B0Span5p2_0_5_valid : leaf_adv320B0Span5p2_0_5.Valid model_adv320B0Span5p2_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p2_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false) leaf_adv320B0Span5p2_0_5 (by decide +kernel)
private theorem leaf_adv320B0Span5p2_0_6_valid : leaf_adv320B0Span5p2_0_6.Valid model_adv320B0Span5p2_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p2_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true true) leaf_adv320B0Span5p2_0_6 (by decide +kernel)
private theorem leaf_adv320B0Span5p2_0_7_valid : leaf_adv320B0Span5p2_0_7.Valid model_adv320B0Span5p2_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p2_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false) leaf_adv320B0Span5p2_0_7 (by decide +kernel)
private theorem leaf_adv320B0Span5p2_0_8_valid : leaf_adv320B0Span5p2_0_8.Valid model_adv320B0Span5p2_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p2_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 1 false false) leaf_adv320B0Span5p2_0_8 (by decide +kernel)
private theorem leaf_adv320B0Span5p2_0_9_valid : leaf_adv320B0Span5p2_0_9.Valid model_adv320B0Span5p2_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p2_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 true false) leaf_adv320B0Span5p2_0_9 (by decide +kernel)
private theorem leaf_adv320B0Span5p2_0_10_valid : leaf_adv320B0Span5p2_0_10.Valid model_adv320B0Span5p2_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p2_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 true true).bisect 1 true false) leaf_adv320B0Span5p2_0_10 (by decide +kernel)
private theorem leaf_adv320B0Span5p2_0_11_valid : leaf_adv320B0Span5p2_0_11.Valid model_adv320B0Span5p2_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p2_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 true true).bisect 1 true true) leaf_adv320B0Span5p2_0_11 (by decide +kernel)
private theorem leaf_adv320B0Span5p2_0_12_valid : leaf_adv320B0Span5p2_0_12.Valid model_adv320B0Span5p2_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p2_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 0 false false) leaf_adv320B0Span5p2_0_12 (by decide +kernel)
private theorem leaf_adv320B0Span5p2_0_13_valid : leaf_adv320B0Span5p2_0_13.Valid model_adv320B0Span5p2_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p2_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 true false) leaf_adv320B0Span5p2_0_13 (by decide +kernel)
private theorem leaf_adv320B0Span5p2_0_14_valid : leaf_adv320B0Span5p2_0_14.Valid model_adv320B0Span5p2_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p2_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 true true).bisect 0 true false) leaf_adv320B0Span5p2_0_14 (by decide +kernel)
private theorem leaf_adv320B0Span5p2_0_15_valid : leaf_adv320B0Span5p2_0_15.Valid model_adv320B0Span5p2_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p2_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 true true).bisect 0 true true) leaf_adv320B0Span5p2_0_15 (by decide +kernel)
private theorem leaf_adv320B0Span5p2_0_16_valid : leaf_adv320B0Span5p2_0_16.Valid model_adv320B0Span5p2_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p2_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false false) leaf_adv320B0Span5p2_0_16 (by decide +kernel)
private theorem leaf_adv320B0Span5p2_0_17_valid : leaf_adv320B0Span5p2_0_17.Valid model_adv320B0Span5p2_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p2_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 0 false false) leaf_adv320B0Span5p2_0_17 (by decide +kernel)
private theorem leaf_adv320B0Span5p2_0_18_valid : leaf_adv320B0Span5p2_0_18.Valid model_adv320B0Span5p2_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p2_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 0 false true).bisect 1 false false) leaf_adv320B0Span5p2_0_18 (by decide +kernel)
private theorem leaf_adv320B0Span5p2_0_19_valid : leaf_adv320B0Span5p2_0_19.Valid model_adv320B0Span5p2_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p2_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 0 false true).bisect 1 false true) leaf_adv320B0Span5p2_0_19 (by decide +kernel)
private theorem leaf_adv320B0Span5p2_0_20_valid : leaf_adv320B0Span5p2_0_20.Valid model_adv320B0Span5p2_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p2_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false false) leaf_adv320B0Span5p2_0_20 (by decide +kernel)
private theorem leaf_adv320B0Span5p2_0_21_valid : leaf_adv320B0Span5p2_0_21.Valid model_adv320B0Span5p2_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p2_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false true) leaf_adv320B0Span5p2_0_21 (by decide +kernel)
private theorem leaf_adv320B0Span5p2_0_22_valid : leaf_adv320B0Span5p2_0_22.Valid model_adv320B0Span5p2_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p2_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false false) leaf_adv320B0Span5p2_0_22 (by decide +kernel)
private theorem leaf_adv320B0Span5p2_0_23_valid : leaf_adv320B0Span5p2_0_23.Valid model_adv320B0Span5p2_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p2_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false true) leaf_adv320B0Span5p2_0_23 (by decide +kernel)

private theorem valid_adv320B0Span5p2_0 : tree_adv320B0Span5p2_0.Valid model_adv320B0Span5p2_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv320B0Span5p2_0_0_valid,⟨leaf_adv320B0Span5p2_0_1_valid,⟨leaf_adv320B0Span5p2_0_2_valid,leaf_adv320B0Span5p2_0_3_valid⟩⟩⟩,⟨⟨leaf_adv320B0Span5p2_0_4_valid,⟨leaf_adv320B0Span5p2_0_5_valid,leaf_adv320B0Span5p2_0_6_valid⟩⟩,⟨⟨leaf_adv320B0Span5p2_0_7_valid,⟨leaf_adv320B0Span5p2_0_8_valid,⟨leaf_adv320B0Span5p2_0_9_valid,⟨leaf_adv320B0Span5p2_0_10_valid,leaf_adv320B0Span5p2_0_11_valid⟩⟩⟩⟩,⟨⟨leaf_adv320B0Span5p2_0_12_valid,⟨leaf_adv320B0Span5p2_0_13_valid,⟨leaf_adv320B0Span5p2_0_14_valid,leaf_adv320B0Span5p2_0_15_valid⟩⟩⟩,⟨leaf_adv320B0Span5p2_0_16_valid,⟨⟨leaf_adv320B0Span5p2_0_17_valid,⟨leaf_adv320B0Span5p2_0_18_valid,leaf_adv320B0Span5p2_0_19_valid⟩⟩,⟨⟨leaf_adv320B0Span5p2_0_20_valid,leaf_adv320B0Span5p2_0_21_valid⟩,⟨leaf_adv320B0Span5p2_0_22_valid,leaf_adv320B0Span5p2_0_23_valid⟩⟩⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B0Span5p2_0 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p2_0.orders model_adv320B0Span5p2_0.signs := by
    simpa only [model_adv320B0Span5p2_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p2_0.orders model_adv320B0Span5p2_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p2_0.orders model_adv320B0Span5p2_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p2_0.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p2_0_0_valid
    · exact cap_adv320B0Span5p2_0_1_valid
    · exact cap_adv320B0Span5p2_0_2_valid
    · exact cap_adv320B0Span5p2_0_3_valid
    · exact cap_adv320B0Span5p2_0_4_valid
    · exact cap_adv320B0Span5p2_0_5_valid
    · exact cap_adv320B0Span5p2_0_6_valid
    · exact cap_adv320B0Span5p2_0_7_valid
    · exact cap_adv320B0Span5p2_0_8_valid
    · exact cap_adv320B0Span5p2_0_9_valid
    · exact cap_adv320B0Span5p2_0_10_valid
  have hExtra : model_adv320B0Span5p2_0.extra.eval (chartPoint p X)≤model_adv320B0Span5p2_0.extra.bound := by
    simp only [model_adv320B0Span5p2_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p2_0.signs i (model_adv320B0Span5p2_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p2_0 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p2_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p2_0 valid_adv320B0Span5p2_0
private def cap_adv320B0Span5p2_1_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(39062500081/39062500000:ℚ),(24185781/100000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p2_1_1_valid : cap_adv320B0Span5p2_1_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p2_1_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p2_1_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(10452569/25000000:ℚ),(4595667/20000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p2_1_2_valid : cap_adv320B0Span5p2_1_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p2_1_2) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p2_1 : ChartReplay 64 17 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 57387326287338376663115568109658658866888713660526500202963495870898281216695610229905917183749929324331279540705616852317371602189991662948403820174863794383155603029564892940912899847481484684856067181678490547841701065546323330148572149895600237830325109855545702693617008381593599456903960355519502015883020777617868115638972745234328751774012099585662847106441587482423715610452992450649126643369957736488956726457819957641282853237514 j.val
  caps := ![cap_adv320B0Span5p2_0_0,cap_adv320B0Span5p2_1_1,cap_adv320B0Span5p2_1_2,cap_adv320B0Span5p2_0_1,cap_adv320B0Span5p2_0_2]
  extra := asRow 0 0

private def leaf_adv320B0Span5p2_1_0 : ReplayLeaf 17 5 := (decodeReplayLeaf 16 944736736002196575392306712349509704522717357212506989911934065630367421035422872944252219507554658665461041433471928790688671882315157180076596035006675026042856640250969666494965495160040189072476996301033796306232811587525985685888167646802049 (-984490563606861267/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p2_1_1 : ReplayLeaf 17 5 := (decodeReplayLeaf 16 1089036084665452917681063120224669819815339537611886544362179201264087015991456044579644874954452116029224138960476559755456312595561347745497438682418100797821749508536525153731422567151508999147534147925511524910774453605298180159638171843821826 (-30724053533633525421/7812500000000000000:ℚ) true)
private def leaf_adv320B0Span5p2_1_2 : ReplayLeaf 17 5 := (decodeReplayLeaf 16 1416563535846784483869157114130610816912758961062000680992784924688702909992694925632382651674862802665823229043828572079127592156407743925356903612315366633005033062841942425897345621136320025573431577979312327099669417490766488014225478281724034 (-98318100716673870741/25000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p2_1_3 : ReplayLeaf 17 5 := (decodeReplayLeaf 16 1630224117626417201576140783578405112412439202126891531748668338939257690865567509721643747483498115744965703813379015974691695300457438987144673824620697949398495142820675307888015732044875911922782919959252141986944731634134612013335597724877060 (-1894463667730936036971/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p2_1_4 : ReplayLeaf 17 5 := (decodeReplayLeaf 13 72224309897349794835090923994538165001246358827278642963382842168701864319629341453451322463951666017529220606945306929128403927586039040393135733573013727692512106618489064899388719492863566462910724 (-30824277684110780121/7812500000000000000:ℚ) true)

private def tree_adv320B0Span5p2_1 : ChartTree 17 5 :=
  .split 0 false
    (.leaf leaf_adv320B0Span5p2_1_0)
    (.split 1 false
      (.leaf leaf_adv320B0Span5p2_1_1)
      (.split 0 true
        (.leaf leaf_adv320B0Span5p2_1_2)
        (.split 1 true
          (.leaf leaf_adv320B0Span5p2_1_3)
          (.leaf leaf_adv320B0Span5p2_1_4))))

private theorem support_adv320B0Span5p2_1 : ∀ j, ((model_adv320B0Span5p2_1.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p2_1_0_valid : leaf_adv320B0Span5p2_1_0.Valid model_adv320B0Span5p2_1 ((tailRatioRanges (1:ℚ)).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p2_1) (R:=(tailRatioRanges (1:ℚ)).bisect 0 false false) leaf_adv320B0Span5p2_1_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p2_1_1_valid : leaf_adv320B0Span5p2_1_1.Valid model_adv320B0Span5p2_1 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p2_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false) leaf_adv320B0Span5p2_1_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p2_1_2_valid : leaf_adv320B0Span5p2_1_2.Valid model_adv320B0Span5p2_1 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p2_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true false) leaf_adv320B0Span5p2_1_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p2_1_3_valid : leaf_adv320B0Span5p2_1_3.Valid model_adv320B0Span5p2_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p2_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) leaf_adv320B0Span5p2_1_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p2_1_4_valid : leaf_adv320B0Span5p2_1_4.Valid model_adv320B0Span5p2_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p2_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true) leaf_adv320B0Span5p2_1_4 (by decide +kernel)

private theorem valid_adv320B0Span5p2_1 : tree_adv320B0Span5p2_1.Valid model_adv320B0Span5p2_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv320B0Span5p2_1_0_valid,⟨leaf_adv320B0Span5p2_1_1_valid,⟨leaf_adv320B0Span5p2_1_2_valid,⟨leaf_adv320B0Span5p2_1_3_valid,leaf_adv320B0Span5p2_1_4_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B0Span5p2_1 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p2_1.orders model_adv320B0Span5p2_1.signs := by
    simpa only [model_adv320B0Span5p2_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p2_1.orders model_adv320B0Span5p2_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p2_1.orders model_adv320B0Span5p2_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p2_1.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p2_0_0_valid
    · exact cap_adv320B0Span5p2_1_1_valid
    · exact cap_adv320B0Span5p2_1_2_valid
    · exact cap_adv320B0Span5p2_0_1_valid
    · exact cap_adv320B0Span5p2_0_2_valid
  have hExtra : model_adv320B0Span5p2_1.extra.eval (chartPoint p X)≤model_adv320B0Span5p2_1.extra.bound := by
    simp only [model_adv320B0Span5p2_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p2_1.signs i (model_adv320B0Span5p2_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p2_1 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p2_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p2_1 valid_adv320B0Span5p2_1
private def model_adv320B0Span5p2_2 : ChartReplay 64 18 4 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 1644798752010817960875995537100988766660927477190231567130558542242314038574028394621839348486934366581861838120320754126741460283590242997213941308612373447192109406022675863784681281886828030046771011505492718378244370727901915218002797952017238394201480679420069110611217642500692826879840842798800269518815924267521956294526211544548938297867470713398052664540383163062514928114674178292938322341439056260602879078344692811435229469556832824563456129630036337630 j.val
  caps := ![cap_adv320B0Span5p2_0_0,cap_adv320B0Span5p2_1_2,cap_adv320B0Span5p2_0_1,cap_adv320B0Span5p2_0_2]
  extra := asRow 0 0

private def leaf_adv320B0Span5p2_2_0 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 949769524083138279165088888194463983317719625275402126358218284134283680182912572005864418911419953568096284486401395617945320892008734100343964747017515107409282902407639768311404513676210705736092305048679875028585790446914320916015098675016192 (-989479622991828525297/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p2_2_1 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 1082537349239602624927768157267750234712419429083860496266241064496469664733715328643267995851960991708234661437843510090881078073598395305833188902785728475400386259092239721303655988883605428358277655352068875810165711210641533575986307599061248 (-246040870817815858017/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p2_2_2 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 1580655009974986042272584865378222833263668928833518317484586031124273819062103542596108686834438588432558166825896650804251983125110902172929063478102613663978330781466047539240697696760502703537285256492667772875831353645241482297960807058825473 (-988862255327012286177/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p2_2_3 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 1294338518728920171060905546497688380883046631178484123244949164613015303771071904017658423516826884343039037393941133964855293475719050640762509219098480214476603962040336552982620449801035982766617952762417336783080643834154632567897887727878401 (-246985497268552725759/62500000000000000000:ℚ) true)

private def tree_adv320B0Span5p2_2 : ChartTree 18 4 :=
  .split 1 false
    (.leaf leaf_adv320B0Span5p2_2_0)
    (.split 0 false
      (.leaf leaf_adv320B0Span5p2_2_1)
      (.split 1 true
        (.leaf leaf_adv320B0Span5p2_2_2)
        (.leaf leaf_adv320B0Span5p2_2_3)))

private theorem support_adv320B0Span5p2_2 : ∀ j, ((model_adv320B0Span5p2_2.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p2_2_0_valid : leaf_adv320B0Span5p2_2_0.Valid model_adv320B0Span5p2_2 ((tailRatioRanges (1:ℚ)).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p2_2) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false false) leaf_adv320B0Span5p2_2_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p2_2_1_valid : leaf_adv320B0Span5p2_2_1.Valid model_adv320B0Span5p2_2 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p2_2) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false) leaf_adv320B0Span5p2_2_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p2_2_2_valid : leaf_adv320B0Span5p2_2_2.Valid model_adv320B0Span5p2_2 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p2_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false) leaf_adv320B0Span5p2_2_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p2_2_3_valid : leaf_adv320B0Span5p2_2_3.Valid model_adv320B0Span5p2_2 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p2_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true) leaf_adv320B0Span5p2_2_3 (by decide +kernel)

private theorem valid_adv320B0Span5p2_2 : tree_adv320B0Span5p2_2.Valid model_adv320B0Span5p2_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv320B0Span5p2_2_0_valid,⟨leaf_adv320B0Span5p2_2_1_valid,⟨leaf_adv320B0Span5p2_2_2_valid,leaf_adv320B0Span5p2_2_3_valid⟩⟩⟩

theorem middlePrimal_replay_adv320B0Span5p2_2 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p2_2.orders model_adv320B0Span5p2_2.signs := by
    simpa only [model_adv320B0Span5p2_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p2_2.orders model_adv320B0Span5p2_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p2_2.orders model_adv320B0Span5p2_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p2_2.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p2_0_0_valid
    · exact cap_adv320B0Span5p2_1_2_valid
    · exact cap_adv320B0Span5p2_0_1_valid
    · exact cap_adv320B0Span5p2_0_2_valid
  have hExtra : model_adv320B0Span5p2_2.extra.eval (chartPoint p X)≤model_adv320B0Span5p2_2.extra.bound := by
    simp only [model_adv320B0Span5p2_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p2_2.signs i (model_adv320B0Span5p2_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p2_2 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p2_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p2_2 valid_adv320B0Span5p2_2

private def model_adv320B0Span5p2_3 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 184781040655992117294092867600439538068940612170352275991669255399934851244606 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p2_3_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 11 2322078634387762508749634177728269424502528536069915292672377412670893315297635508733881049350597205951611704901620827464171483346256975017537002202256690749000256933888 (-6136688848801104687/1562500000000000000:ℚ) true)

private def tree_adv320B0Span5p2_3 : ChartTree 3 0 :=
  .leaf leaf_adv320B0Span5p2_3_0

private theorem support_adv320B0Span5p2_3 : ∀ j, ((model_adv320B0Span5p2_3.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p2_3_0_valid : leaf_adv320B0Span5p2_3_0.Valid model_adv320B0Span5p2_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p2_3) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p2_3_0 (by decide +kernel)

private theorem valid_adv320B0Span5p2_3 : tree_adv320B0Span5p2_3.Valid model_adv320B0Span5p2_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p2_3_0_valid

theorem middlePrimal_replay_adv320B0Span5p2_3 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p2_3.orders model_adv320B0Span5p2_3.signs := by
    simpa only [model_adv320B0Span5p2_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p2_3.orders model_adv320B0Span5p2_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p2_3.orders model_adv320B0Span5p2_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p2_3.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p2_3.extra.eval (chartPoint p X)≤model_adv320B0Span5p2_3.extra.bound := by
    simp only [model_adv320B0Span5p2_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p2_3.signs i (model_adv320B0Span5p2_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p2_3 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p2_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p2_3 valid_adv320B0Span5p2_3
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (16/5 : ℝ)≤p) (hb : p≤(13/4 : ℝ))
    (i : Fin 4) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 4 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]]]
    let S : Fin 4 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![false,true,true]],![![true,true,true],![true,true,true],![false,false,true]],![![true,true,true],![true,true,true],![false,true,false]],![![true,true,true],![true,true,true],![false,false,false]]]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span5p2_0 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p2_1 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p2_2 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p2_3 p ha hb X h

#print axioms solution
