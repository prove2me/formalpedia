-- Prove2me | solution 1 for Hlawka330.advB2Span2p82
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:18:43.029916+00:00
-- url     : https://prove2.me/submissions/f0f1f39b-fea8-46a5-a980-bdb798b4fe6b

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B2Span2N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10110187888589, 10110187888592), (10220724972794, 10220724972797), (10331609660340, 10331609660343),
  (10442840378331, 10442840378334), (10554415572870, 10554415572873), (10666333708688, 10666333708691), (10778593268780, 10778593268783),
  (10891192754058, 10891192754061), (11004130683008, 11004130683011), (11117405591354, 11117405591357), (11231016031737, 11231016031740),
  (11344960573399, 11344960573402), (11459237801874, 11459237801877), (11573846318686, 11573846318689), (11688784741062, 11688784741065),
  (11804051701643, 11804051701646), (11919645848206, 11919645848209), (12035565843397, 12035565843400), (12151810364461, 12151810364464),
  (12268378102989, 12268378102992), (12385267764664, 12385267764667), (12502478069015, 12502478069018), (12620007749182, 12620007749185),
  (12737855551673, 12737855551676), (12856020236147, 12856020236150), (12974500575182, 12974500575185), (13093295354061, 13093295354064),
  (13212403370558, 13212403370561), (13331823434733, 13331823434736), (13451554368726, 13451554368729), (13571595006558, 13571595006561),
  (13691944193940, 13691944193943), (13812600788082, 13812600788085), (13933563657507, 13933563657510), (14054831681870, 14054831681873),
  (14176403751782, 14176403751785), (14298278768635, 14298278768638), (14420455644434, 14420455644437), (14542933301628, 14542933301631),
  (14665710672953, 14665710672956), (14788786701269, 14788786701272), (14912160339403, 14912160339406), (15035830550003, 15035830550006),
  (15159796305384, 15159796305387), (15284056587383, 15284056587386), (15408610387218, 15408610387221), (15533456705346, 15533456705349),
  (15658594551326, 15658594551329), (15784022943687, 15784022943690), (15909740909795, 15909740909798), (16035747485724, 16035747485727),
  (16162041716129, 16162041716132), (16288622654126, 16288622654129), (16415489361166, 16415489361169), (16542640906917, 16542640906920),
  (16670076369152, 16670076369155), (16797794833630, 16797794833633), (16925795393985, 16925795393988), (17054077151616, 17054077151619),
  (17182639215581, 17182639215584), (17311480702490, 17311480702493), (17440600736401, 17440600736404), (17569998448718, 17569998448721),
  (17699672978095, 17699672978098), (17829623470331, 17829623470334), (17959849078279, 17959849078282), (18090348961753, 18090348961756),
  (18221122287430, 18221122287433), (18352168228764, 18352168228767), (18483485965893, 18483485965896), (18615074685555, 18615074685558),
  (18746933580999, 18746933581002), (18879061851903, 18879061851906), (19011458704288, 19011458704291), (19144123350439, 19144123350442),
  (19277055008825, 19277055008828), (19410252904019, 19410252904022), (19543716266621, 19543716266624), (19677444333183, 19677444333186),
  (19811436346133, 19811436346136), (19945691553704, 19945691553707), (20080209209858, 20080209209861), (20214988574219, 20214988574222),
  (20350028912004, 20350028912007), (20485329493949, 20485329493952), (20620889596249, 20620889596252), (20756708500484, 20756708500487),
  (20892785493563, 20892785493566), (21029119867651, 21029119867654), (21165710920112, 21165710920115), (21302557953448, 21302557953451),
  (21439660275231, 21439660275234), (21577017198052, 21577017198055), (21714628039455, 21714628039458), (21852492121884, 21852492121887),
  (21990608772623, 21990608772626), (22128977323740, 22128977323743), (22267597112037, 22267597112040), (22406467478987, 22406467478990),
  (22545587770686, 22545587770689), (22684957337802, 22684957337805), (22824575535518, 22824575535521), (22964441723486, 22964441723489),
  (23104555265772, 23104555265775), (23244915530812, 23244915530815), (23385521891359, 23385521891362), (23526373724437, 23526373724440),
  (23667470411294, 23667470411297), (23808811337354, 23808811337357), (23950395892175, 23950395892178), (24092223469398, 24092223469401),
  (24234293466709, 24234293466712), (24376605285792, 24376605285795), (24519158332284, 24519158332287), (24661952015737, 24661952015740),
  (24804985749575, 24804985749578), (24948258951049, 24948258951052), (25091771041202, 25091771041205), (25235521444825, 25235521444828),
  (25379509590422, 25379509590425), (25523734910164, 25523734910167), (25668196839858, 25668196839861), (25812894818905, 25812894818908),
  (25957828290266, 25957828290269), (26102996700423, 26102996700426), (26248399499341, 26248399499344), (26394036140438, 26394036140441),
  (26539906080546, 26539906080549)
]

def supportGridAdverse375BLower330B2Span2N128 : PowerGrid 128 := ⟨fun i => gridExponentsAdverse375BLower330B2Span2N128[i.val]!⟩

theorem supportGridValidAdverse375BLower330B2Span2N128 : supportGridAdverse375BLower330B2Span2N128.Valid (69/49:ℚ) (69/49:ℚ) := by
  refine ⟨?_, by decide +kernel⟩
  intro i
  fin_cases i <;> decide +kernel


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
private def cap_adv330B2Span2p82_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(526231/50000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_adv330B2Span2p82_0_0_valid : cap_adv330B2Span2p82_0_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span2p82_0_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span2p82_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(526231/50000000:ℚ),(7999/4000000:ℚ)⟩⟩

private theorem cap_adv330B2Span2p82_0_1_valid : cap_adv330B2Span2p82_0_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span2p82_0_1) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span2p82_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(526231/50000000:ℚ),(526231/50000000:ℚ)⟩⟩

private theorem cap_adv330B2Span2p82_0_2_valid : cap_adv330B2Span2p82_0_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span2p82_0_2) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span2p82_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2494671955127/2500000000000:ℚ),(525917/50000000:ℚ),(1904949/100000000:ℚ)⟩⟩

private theorem cap_adv330B2Span2p82_0_3_valid : cap_adv330B2Span2p82_0_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span2p82_0_3) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span2p82_0_4 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9782842759453/10000000000000:ℚ),(38042/390625:ℚ),(1340793/25000000:ℚ)⟩⟩

private theorem cap_adv330B2Span2p82_0_4_valid : cap_adv330B2Span2p82_0_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span2p82_0_4) (p:=(17/5:ℚ)) (caps:=![⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span2p82_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5395607/100000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_adv330B2Span2p82_0_5_valid : cap_adv330B2Span2p82_0_5.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span2p82_0_5) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span2p82_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2445710686377/2500000000000:ℚ),(8367/800000:ℚ),(38042/390625:ℚ)⟩⟩

private theorem cap_adv330B2Span2p82_0_6_valid : cap_adv330B2Span2p82_0_6.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span2p82_0_6) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span2p82_0_7 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2445710686377/2500000000000:ℚ),(38042/390625:ℚ),(8367/800000:ℚ)⟩⟩

private theorem cap_adv330B2Span2p82_0_7_valid : cap_adv330B2Span2p82_0_7.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span2p82_0_7) (p:=(17/5:ℚ)) (caps:=![⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span2p82_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9782842759453/10000000000000:ℚ),(1340793/25000000:ℚ),(38042/390625:ℚ)⟩⟩

private theorem cap_adv330B2Span2p82_0_8_valid : cap_adv330B2Span2p82_0_8.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span2p82_0_8) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span2p82_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(1268841/25000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_adv330B2Span2p82_0_9_valid : cap_adv330B2Span2p82_0_9.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span2p82_0_9) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span2p82_0_10 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(19915681/50000000:ℚ),(863841/4000000:ℚ)⟩⟩

private theorem cap_adv330B2Span2p82_0_10_valid : cap_adv330B2Span2p82_0_10.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span2p82_0_10) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span2p82_0_11 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_adv330B2Span2p82_0_11_valid : cap_adv330B2Span2p82_0_11.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span2p82_0_11) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span2p82_0_12 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(19915681/50000000:ℚ),(1268841/25000000:ℚ)⟩⟩

private theorem cap_adv330B2Span2p82_0_12_valid : cap_adv330B2Span2p82_0_12.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span2p82_0_12) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span2p82_0_13 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_adv330B2Span2p82_0_13_valid : cap_adv330B2Span2p82_0_13.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span2p82_0_13) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span2p82_0_14 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5395607/100000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_adv330B2Span2p82_0_14_valid : cap_adv330B2Span2p82_0_14.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span2p82_0_14) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span2p82_0_15 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(863841/4000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_adv330B2Span2p82_0_15_valid : cap_adv330B2Span2p82_0_15.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span2p82_0_15) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B2Span2p82_0 : ChartReplay 128 63 16 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 51766054277517137108990590686579214385058409553832917345542355271593040715546721067638720577805337038048150531518088269518605930577738253854469943531112221561291498906768868692409380702531625434467624471302345682905378729369889706869322725180584302233524042314676989985085420505066841932865390275503194453103015759079305391493345897424124457546520813643112164305521758458045173958111334581410761224187494919808702393573664642722511208642440528161259589569205793937410814113948241383397132700814696199972546491256105674591887262236933859458593286075092551025926030152815711857028944239606547013162481601367982855166753577725935474844666059297941528303533908562327722647425026185898996542920064394948987497572836062207228095967859507555461240162178635584941208492618779290027864010281621361625330689214509408692526413520579645214123713821084293065737858126482921849805662429678585302064449677478065723941654883181104424144616453798411003231320204776658007378639812381168206493786298172933668375394895420776732188389396198266519578786685656584292077354450478961691329490036912102152829951349186235780577630773939593422424705375051639023738472826596076793717964666883887773065563673348581907532641905534082677934575830022609714865957096616595539077322145349660459995854111562919360070223856457139017556602998220821291507737686329252259760384064324366481410737072572239130325554350439420442697776543837377878025050811758909239664224492571172183083910616306892915981124090312627868344325322951393277748753996611024433472455518384470949898706570917641320499622231574163327785820207519761506185397865491631021450172043328466390411864028677 j.val
  caps := ![cap_adv330B2Span2p82_0_0,cap_adv330B2Span2p82_0_1,cap_adv330B2Span2p82_0_2,cap_adv330B2Span2p82_0_3,cap_adv330B2Span2p82_0_4,cap_adv330B2Span2p82_0_5,cap_adv330B2Span2p82_0_6,cap_adv330B2Span2p82_0_7,cap_adv330B2Span2p82_0_8,cap_adv330B2Span2p82_0_9,cap_adv330B2Span2p82_0_10,cap_adv330B2Span2p82_0_11,cap_adv330B2Span2p82_0_12,cap_adv330B2Span2p82_0_13,cap_adv330B2Span2p82_0_14,cap_adv330B2Span2p82_0_15]
  extra := asRow 0 0

private def leaf_adv330B2Span2p82_0_0 : ReplayLeaf 63 16 := (decodeReplayLeaf 16 3832629068344583868204488864106442725469252320343929180027010612508468574096620316757526741635311271737294804199365874231311671753831051289881360997001030133456576705103336927758025460227162211171023741639476787598612018991722480641351054616948864 (-220714817214777453/50000000000000000:ℚ) true)
private def leaf_adv330B2Span2p82_0_1 : ReplayLeaf 63 16 := (decodeReplayLeaf 16 3828225730407333862990915877249053889343513533522064715950538076272199188091543667765922171728485628262645818588652065708758158308415347815845912710606104782216523938361886817302649691264293377996897736187730713233725749326590361594713888630440192 (-6889413665960248209/1562500000000000000:ℚ) true)
private def leaf_adv330B2Span2p82_0_2 : ReplayLeaf 63 16 := (decodeReplayLeaf 16 3717083917013376336143962517708019608307944645375667013866704196091188193659433732073631264842916260623184359254608357986896579542310847832881316067001527248600910452675116559431420515594277833648429248137715341772355126987541380935176885156462720 (-1672349697790647/390625000000000:ℚ) true)
private def leaf_adv330B2Span2p82_0_3 : ReplayLeaf 63 16 := (decodeReplayLeaf 16 3776764182956602924978992310819350352710061393978847722012154280307418999939700261154375871986271465738558730528617234175133661369508185620654733590737445738868713936389928228011913438045860582011275495638071538592050204433955061091633036579389701 (-54374412702814048029/12500000000000000000:ℚ) true)
private def leaf_adv330B2Span2p82_0_4 : ReplayLeaf 63 16 := (decodeReplayLeaf 16 3819565412240248149118853316425475516022558252077148922233975569334826486636634791213836730843753627546310970199680810692499183057515451472048787166507484551019386111472725035455892807584901111389347348324607314484598198762197077751825545041764613 (-1099812518999017426767/250000000000000000000:ℚ) true)
private def leaf_adv330B2Span2p82_0_5 : ReplayLeaf 63 16 := (decodeReplayLeaf 16 3705442058705264647045739738518149469220132026304657079612205555864576087898603981707065742809246237622798521735029124052518320875369158776936872103433271818765229634245647458663458706339662326160017034320850200730074134150380389026496610372055168 (-106695163043867109/25000000000000000:ℚ) true)
private def leaf_adv330B2Span2p82_0_6 : ReplayLeaf 63 16 := (decodeReplayLeaf 16 3812285477248495001552886401605408576528168059027137559669397199500100585342227543479267057184768357072834606008544841259473800765256088961324143951904427914580541037275250726494745497871762029351537344101064440968276912820949688059627525032681733 (-219543262227368277627/50000000000000000000:ℚ) true)
private def leaf_adv330B2Span2p82_0_7 : ReplayLeaf 63 16 := (decodeReplayLeaf 16 3547582286862423359803033804464555419516690439835300579834838024690188491863642252547586793758342157809869147239904960248722024230580165886013420721036687556237978501386509320168592392263589202252558593594155191773220290765372466708810701786083458 (-51074860077120849/12500000000000000:ℚ) true)
private def leaf_adv330B2Span2p82_0_8 : ReplayLeaf 63 16 := (decodeReplayLeaf 16 3645332435145196242954259967347759187162036101648407669034823577258518648353954255037226384736661029330636165657532263345336825897994687415518005325980635250347817084451869035952630576092052186614030785975164356212242715796276931957567413657759872 (-52482179651711799/12500000000000000:ℚ) true)
private def leaf_adv330B2Span2p82_0_9 : ReplayLeaf 63 16 := (decodeReplayLeaf 16 3776480297451509293528935058902965722014092276613027788000847936497024221541416409194560419725455596100315425237470874610284134670665955294821653058313031840032929538992306968944955459344046249153443377365538393258377288631020165694537233994039424 (-217481306288670171/50000000000000000:ℚ) true)
private def leaf_adv330B2Span2p82_0_10 : ReplayLeaf 63 16 := (decodeReplayLeaf 16 3729217306963530884260342644621765773385050989987000927495326548940325137239343220936057139304628112650027961931983155357942166716741604831288285678662964755704741324933973520403921533352443831232049975948715769930609067225371780729591160146637067 (-2147595036161763429663/500000000000000000000:ℚ) true)
private def leaf_adv330B2Span2p82_0_11 : ReplayLeaf 63 16 := (decodeReplayLeaf 16 3674032533000772904273766685488750210211671098415461546216723362842464068700695540421950343054977516162443797031852781177644050415005634295190899051938575189156122243247969510821737912513668158140546146927470212401688683885374601702910000599548032 (-42316300928293287/10000000000000000:ℚ) true)
private def leaf_adv330B2Span2p82_0_12 : ReplayLeaf 63 16 := (decodeReplayLeaf 16 3785111807712489480661418192620759961377550136897042318673940440415989684929599024016511165153032647329971982819798633245588518210444618166602569538776021899639012559598998313749238699275708529136210911082126049080491626830078921470223247108366468 (-272472975420466273251/62500000000000000000:ℚ) true)
private def leaf_adv330B2Span2p82_0_13 : ReplayLeaf 63 16 := (decodeReplayLeaf 16 3745242394977869068871118542383253069341426636342885675840191588906351567128507939976074334985956215767121725471308534495910162246805442675600007602743849146960934395211423837768866860776694770872718965024128737582863305381581994040466151656460416 (-2696257023342653637/625000000000000000:ℚ) true)
private def leaf_adv330B2Span2p82_0_14 : ReplayLeaf 63 16 := (decodeReplayLeaf 16 3610696423956994278419785469550400732052013731834750582974130138611986854613356971857936303328842328868958395855780992718208801727969404232636955696734981182866083988289879982154880818364099602380922560050235983745648455249210974519662064778670210 (-2079340817454333/500000000000000:ℚ) true)

private def tree_adv330B2Span2p82_0 : ChartTree 63 16 :=
  .split 1 false
    (.split 2 true
      (.split 1 true
        (.split 2 false
          (.split 0 false
            (.split 0 true
              (.split 1 false
                (.split 2 true
                  (.split 2 false
                    (.split 1 true
                      (.split 0 false
                        (.split 1 true
                          (.leaf leaf_adv330B2Span2p82_0_0)
                          (.leaf leaf_adv330B2Span2p82_0_1))
                        (.leaf leaf_adv330B2Span2p82_0_2))
                      (.leaf leaf_adv330B2Span2p82_0_3))
                    (.leaf leaf_adv330B2Span2p82_0_4))
                  (.leaf leaf_adv330B2Span2p82_0_5))
                (.leaf leaf_adv330B2Span2p82_0_6))
              (.leaf leaf_adv330B2Span2p82_0_7))
            (.leaf leaf_adv330B2Span2p82_0_8))
          (.leaf leaf_adv330B2Span2p82_0_9))
        (.leaf leaf_adv330B2Span2p82_0_10))
      (.leaf leaf_adv330B2Span2p82_0_11))
    (.split 2 true
      (.split 2 false
        (.leaf leaf_adv330B2Span2p82_0_12)
        (.leaf leaf_adv330B2Span2p82_0_13))
      (.leaf leaf_adv330B2Span2p82_0_14))

private theorem support_adv330B2Span2p82_0 : ∀ j, ((model_adv330B2Span2p82_0.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_adv330B2Span2p82_0_0_valid : leaf_adv330B2Span2p82_0_0.Valid model_adv330B2Span2p82_0 (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p82_0) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 true false) leaf_adv330B2Span2p82_0_0 (by decide +kernel)
private theorem leaf_adv330B2Span2p82_0_1_valid : leaf_adv330B2Span2p82_0_1.Valid model_adv330B2Span2p82_0 (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p82_0) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 true true) leaf_adv330B2Span2p82_0_1 (by decide +kernel)
private theorem leaf_adv330B2Span2p82_0_2_valid : leaf_adv330B2Span2p82_0_2.Valid model_adv330B2Span2p82_0 ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p82_0) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_adv330B2Span2p82_0_2 (by decide +kernel)
private theorem leaf_adv330B2Span2p82_0_3_valid : leaf_adv330B2Span2p82_0_3.Valid model_adv330B2Span2p82_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p82_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true true) leaf_adv330B2Span2p82_0_3 (by decide +kernel)
private theorem leaf_adv330B2Span2p82_0_4_valid : leaf_adv330B2Span2p82_0_4.Valid model_adv330B2Span2p82_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p82_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_adv330B2Span2p82_0_4 (by decide +kernel)
private theorem leaf_adv330B2Span2p82_0_5_valid : leaf_adv330B2Span2p82_0_5.Valid model_adv330B2Span2p82_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p82_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) leaf_adv330B2Span2p82_0_5 (by decide +kernel)
private theorem leaf_adv330B2Span2p82_0_6_valid : leaf_adv330B2Span2p82_0_6.Valid model_adv330B2Span2p82_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p82_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false true) leaf_adv330B2Span2p82_0_6 (by decide +kernel)
private theorem leaf_adv330B2Span2p82_0_7_valid : leaf_adv330B2Span2p82_0_7.Valid model_adv330B2Span2p82_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p82_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 0 true true) leaf_adv330B2Span2p82_0_7 (by decide +kernel)
private theorem leaf_adv330B2Span2p82_0_8_valid : leaf_adv330B2Span2p82_0_8.Valid model_adv330B2Span2p82_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p82_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true) leaf_adv330B2Span2p82_0_8 (by decide +kernel)
private theorem leaf_adv330B2Span2p82_0_9_valid : leaf_adv330B2Span2p82_0_9.Valid model_adv330B2Span2p82_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p82_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv330B2Span2p82_0_9 (by decide +kernel)
private theorem leaf_adv330B2Span2p82_0_10_valid : leaf_adv330B2Span2p82_0_10.Valid model_adv330B2Span2p82_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p82_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_adv330B2Span2p82_0_10 (by decide +kernel)
private theorem leaf_adv330B2Span2p82_0_11_valid : leaf_adv330B2Span2p82_0_11.Valid model_adv330B2Span2p82_0 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p82_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true) leaf_adv330B2Span2p82_0_11 (by decide +kernel)
private theorem leaf_adv330B2Span2p82_0_12_valid : leaf_adv330B2Span2p82_0_12.Valid model_adv330B2Span2p82_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p82_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false false) leaf_adv330B2Span2p82_0_12 (by decide +kernel)
private theorem leaf_adv330B2Span2p82_0_13_valid : leaf_adv330B2Span2p82_0_13.Valid model_adv330B2Span2p82_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p82_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false true) leaf_adv330B2Span2p82_0_13 (by decide +kernel)
private theorem leaf_adv330B2Span2p82_0_14_valid : leaf_adv330B2Span2p82_0_14.Valid model_adv330B2Span2p82_0 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p82_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true true) leaf_adv330B2Span2p82_0_14 (by decide +kernel)

private theorem valid_adv330B2Span2p82_0 : tree_adv330B2Span2p82_0.Valid model_adv330B2Span2p82_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv330B2Span2p82_0_0_valid,leaf_adv330B2Span2p82_0_1_valid⟩,leaf_adv330B2Span2p82_0_2_valid⟩,leaf_adv330B2Span2p82_0_3_valid⟩,leaf_adv330B2Span2p82_0_4_valid⟩,leaf_adv330B2Span2p82_0_5_valid⟩,leaf_adv330B2Span2p82_0_6_valid⟩,leaf_adv330B2Span2p82_0_7_valid⟩,leaf_adv330B2Span2p82_0_8_valid⟩,leaf_adv330B2Span2p82_0_9_valid⟩,leaf_adv330B2Span2p82_0_10_valid⟩,leaf_adv330B2Span2p82_0_11_valid⟩,⟨⟨leaf_adv330B2Span2p82_0_12_valid,leaf_adv330B2Span2p82_0_13_valid⟩,leaf_adv330B2Span2p82_0_14_valid⟩⟩

theorem middlePrimal_replay_adv330B2Span2p82_0 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B2Span2p82_0.orders model_adv330B2Span2p82_0.signs := by
    simpa only [model_adv330B2Span2p82_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B2Span2p82_0.orders model_adv330B2Span2p82_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B2Span2p82_0.orders model_adv330B2Span2p82_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B2Span2p82_0.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B2Span2p82_0_0_valid
    · exact cap_adv330B2Span2p82_0_1_valid
    · exact cap_adv330B2Span2p82_0_2_valid
    · exact cap_adv330B2Span2p82_0_3_valid
    · exact cap_adv330B2Span2p82_0_4_valid
    · exact cap_adv330B2Span2p82_0_5_valid
    · exact cap_adv330B2Span2p82_0_6_valid
    · exact cap_adv330B2Span2p82_0_7_valid
    · exact cap_adv330B2Span2p82_0_8_valid
    · exact cap_adv330B2Span2p82_0_9_valid
    · exact cap_adv330B2Span2p82_0_10_valid
    · exact cap_adv330B2Span2p82_0_11_valid
    · exact cap_adv330B2Span2p82_0_12_valid
    · exact cap_adv330B2Span2p82_0_13_valid
    · exact cap_adv330B2Span2p82_0_14_valid
    · exact cap_adv330B2Span2p82_0_15_valid
  have hExtra : model_adv330B2Span2p82_0.extra.eval (chartPoint p X)≤model_adv330B2Span2p82_0.extra.bound := by
    simp only [model_adv330B2Span2p82_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B2Span2p82_0.signs i (model_adv330B2Span2p82_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B2Span2p82_0 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_adv330B2Span2p82_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B2Span2p82_0 valid_adv330B2Span2p82_0
private def model_adv330B2Span2p82_1 : ChartReplay 128 33 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 116651518726563105112305521135392697933512805903771721517600753037021435483132404076441016100060623675068447758889609237898343616883661889670027430293308451582085150944487937718206615074079164679935217612592150682616013942034653421630024870935163054087272807917889119374738884525052934026242715104420399446817758346260788572988534795959029162562357576717334738231040659605570810663909556402430935216485124104920518205794071080167929478866061330724427723571936125780124894141820036731896928626065177994238719614998658721075746452576089619689897589094902075936945002113149675223975512897588052331700530947619719185240787031044055193063818372501227225508629766869304665438099055723335393320977330302719441626786919259320315922782251514209615500252488716226606731404777215597981221170373638488654920144857305264899986893285471961800891513911863604744394127911 j.val
  caps := ![cap_adv330B2Span2p82_0_5,cap_adv330B2Span2p82_0_11,cap_adv330B2Span2p82_0_9,cap_adv330B2Span2p82_0_12,cap_adv330B2Span2p82_0_14,cap_adv330B2Span2p82_0_13,cap_adv330B2Span2p82_0_10,cap_adv330B2Span2p82_0_15]
  extra := asRow 0 0

private def leaf_adv330B2Span2p82_1_0 : ReplayLeaf 33 8 := (decodeReplayLeaf 16 3832376204734762175806727744457272305843205230161499754868656988743696084237179594956924175701807544710526333711233580017739638255788111594344097673619631433058389719475803053201597790847903584052383986205295445233659216412677685086488444422815878 (-220700258475466641/50000000000000000:ℚ) true)
private def leaf_adv330B2Span2p82_1_1 : ReplayLeaf 33 8 := (decodeReplayLeaf 16 3613021373051833364976092719466123441137668276401745252700030536004129379138982113029908538942811250028394975383504855056296325177070706741688228430265809370962083844624697025349965377088022668548197250183939983899267304032641243865377030684455169 (-416135938632983872197/100000000000000000000:ℚ) true)
private def leaf_adv330B2Span2p82_1_2 : ReplayLeaf 33 8 := (decodeReplayLeaf 16 3723085885363978438962423952241273574355413696574633374005127208140334759076033138307658563673252334379750485301302587985027780793465212707293160357469172894836678096251638447076875736826048994710079555632145773175735048531409644569227527444463744 (-214406406338438049/50000000000000000:ℚ) true)
private def leaf_adv330B2Span2p82_1_3 : ReplayLeaf 33 8 := (decodeReplayLeaf 16 3788411406932578364020691684323783914906113364442910699140057160537162273439926132101973552575440083485885656122579384807635422109788630953055373109793853475283322864907942141805756406863027963447004656526483070777431788665748692034703752366399618 (-109084199096871/25000000000000:ℚ) true)
private def leaf_adv330B2Span2p82_1_4 : ReplayLeaf 33 8 := (decodeReplayLeaf 16 3812056420533952954794035249738693753905760577191356152928621393256720367477978829626342438176885630457164701602309197035028719351237006404155422069445831756386120184346483801517366000785269118673358524686605816077716917147785017460008262812434560 (-219530072393407389/50000000000000000:ℚ) true)

private def tree_adv330B2Span2p82_1 : ChartTree 33 8 :=
  .split 1 true
    (.split 2 false
      (.split 1 false
        (.split 2 true
          (.leaf leaf_adv330B2Span2p82_1_0)
          (.leaf leaf_adv330B2Span2p82_1_1))
        (.leaf leaf_adv330B2Span2p82_1_2))
      (.leaf leaf_adv330B2Span2p82_1_3))
    (.leaf leaf_adv330B2Span2p82_1_4)

private theorem support_adv330B2Span2p82_1 : ∀ j, ((model_adv330B2Span2p82_1.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_adv330B2Span2p82_1_0_valid : leaf_adv330B2Span2p82_1_0.Valid model_adv330B2Span2p82_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p82_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) leaf_adv330B2Span2p82_1_0 (by decide +kernel)
private theorem leaf_adv330B2Span2p82_1_1_valid : leaf_adv330B2Span2p82_1_1.Valid model_adv330B2Span2p82_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p82_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_adv330B2Span2p82_1_1 (by decide +kernel)
private theorem leaf_adv330B2Span2p82_1_2_valid : leaf_adv330B2Span2p82_1_2.Valid model_adv330B2Span2p82_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p82_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv330B2Span2p82_1_2 (by decide +kernel)
private theorem leaf_adv330B2Span2p82_1_3_valid : leaf_adv330B2Span2p82_1_3.Valid model_adv330B2Span2p82_1 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p82_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true) leaf_adv330B2Span2p82_1_3 (by decide +kernel)
private theorem leaf_adv330B2Span2p82_1_4_valid : leaf_adv330B2Span2p82_1_4.Valid model_adv330B2Span2p82_1 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p82_1) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv330B2Span2p82_1_4 (by decide +kernel)

private theorem valid_adv330B2Span2p82_1 : tree_adv330B2Span2p82_1.Valid model_adv330B2Span2p82_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B2Span2p82_1_0_valid,leaf_adv330B2Span2p82_1_1_valid⟩,leaf_adv330B2Span2p82_1_2_valid⟩,leaf_adv330B2Span2p82_1_3_valid⟩,leaf_adv330B2Span2p82_1_4_valid⟩

theorem middlePrimal_replay_adv330B2Span2p82_1 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B2Span2p82_1.orders model_adv330B2Span2p82_1.signs := by
    simpa only [model_adv330B2Span2p82_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B2Span2p82_1.orders model_adv330B2Span2p82_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B2Span2p82_1.orders model_adv330B2Span2p82_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B2Span2p82_1.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B2Span2p82_0_5_valid
    · exact cap_adv330B2Span2p82_0_11_valid
    · exact cap_adv330B2Span2p82_0_9_valid
    · exact cap_adv330B2Span2p82_0_12_valid
    · exact cap_adv330B2Span2p82_0_14_valid
    · exact cap_adv330B2Span2p82_0_13_valid
    · exact cap_adv330B2Span2p82_0_10_valid
    · exact cap_adv330B2Span2p82_0_15_valid
  have hExtra : model_adv330B2Span2p82_1.extra.eval (chartPoint p X)≤model_adv330B2Span2p82_1.extra.bound := by
    simp only [model_adv330B2Span2p82_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B2Span2p82_1.signs i (model_adv330B2Span2p82_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B2Span2p82_1 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_adv330B2Span2p82_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B2Span2p82_1 valid_adv330B2Span2p82_1
private def model_adv330B2Span2p82_2 : ChartReplay 128 13 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 1804862718322615499365701564369661335405139094868382034117314683821543439706952442322129845922589128122820653180672999469358874707566454811970789589328710509830132136987908374296711165131673168655682103653795240450626644327995775964200659473854109363439698000782761649303279230364870531576689641254550253092847233835670487915857710341584 j.val
  caps := ![cap_adv330B2Span2p82_0_5,cap_adv330B2Span2p82_0_12,cap_adv330B2Span2p82_0_15,cap_adv330B2Span2p82_0_11]
  extra := asRow 0 0

private def leaf_adv330B2Span2p82_2_0 : ReplayLeaf 13 4 := (decodeReplayLeaf 16 3966610472127831170666819912664362033446334152000785212534037742946045439414354353703819292568072652788703547341076145768356101928348974080712019097364492016215633555387750860308551676306512682210400070240239521057751696013938231618170480975462530 (-44151373841830449/10000000000000000:ℚ) true)
private def leaf_adv330B2Span2p82_2_1 : ReplayLeaf 13 4 := (decodeReplayLeaf 16 3753225024084350406253011266468781489946497823431656215571873603681013492822391435173312211431390716721653609998847309904899887100933194918061195298340629768678186794015298532535641427099175980775749951275120280121191554336863664051080388037750912 (-216142067748136041/50000000000000000:ℚ) true)
private def leaf_adv330B2Span2p82_2_2 : ReplayLeaf 13 4 := (decodeReplayLeaf 16 3552610438589579447208657506587887126713260404101410344959605018815826165278526135503726228683649816164160761209499734944266034400881346906343268345103079439152963928650332845783817567448343985431548328540897369414599396692933640843411689523536002 (-102294501868557993/25000000000000000:ℚ) true)

private def tree_adv330B2Span2p82_2 : ChartTree 13 4 :=
  .split 1 true
    (.split 1 false
      (.leaf leaf_adv330B2Span2p82_2_0)
      (.leaf leaf_adv330B2Span2p82_2_1))
    (.leaf leaf_adv330B2Span2p82_2_2)

private theorem support_adv330B2Span2p82_2 : ∀ j, ((model_adv330B2Span2p82_2.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_adv330B2Span2p82_2_0_valid : leaf_adv330B2Span2p82_2_0.Valid model_adv330B2Span2p82_2 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p82_2) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) leaf_adv330B2Span2p82_2_0 (by decide +kernel)
private theorem leaf_adv330B2Span2p82_2_1_valid : leaf_adv330B2Span2p82_2_1.Valid model_adv330B2Span2p82_2 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p82_2) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv330B2Span2p82_2_1 (by decide +kernel)
private theorem leaf_adv330B2Span2p82_2_2_valid : leaf_adv330B2Span2p82_2_2.Valid model_adv330B2Span2p82_2 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p82_2) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv330B2Span2p82_2_2 (by decide +kernel)

private theorem valid_adv330B2Span2p82_2 : tree_adv330B2Span2p82_2.Valid model_adv330B2Span2p82_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv330B2Span2p82_2_0_valid,leaf_adv330B2Span2p82_2_1_valid⟩,leaf_adv330B2Span2p82_2_2_valid⟩

theorem middlePrimal_replay_adv330B2Span2p82_2 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B2Span2p82_2.orders model_adv330B2Span2p82_2.signs := by
    simpa only [model_adv330B2Span2p82_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B2Span2p82_2.orders model_adv330B2Span2p82_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B2Span2p82_2.orders model_adv330B2Span2p82_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B2Span2p82_2.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B2Span2p82_0_5_valid
    · exact cap_adv330B2Span2p82_0_12_valid
    · exact cap_adv330B2Span2p82_0_15_valid
    · exact cap_adv330B2Span2p82_0_11_valid
  have hExtra : model_adv330B2Span2p82_2.extra.eval (chartPoint p X)≤model_adv330B2Span2p82_2.extra.bound := by
    simp only [model_adv330B2Span2p82_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B2Span2p82_2.signs i (model_adv330B2Span2p82_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B2Span2p82_2 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_adv330B2Span2p82_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B2Span2p82_2 valid_adv330B2Span2p82_2
private def cap_adv330B2Span2p82_3_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5395607/100000000:ℚ),(526231/50000000:ℚ)⟩⟩

private theorem cap_adv330B2Span2p82_3_1_valid : cap_adv330B2Span2p82_3_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span2p82_3_1) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B2Span2p82_3 : ChartReplay 128 44 11 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 24695982263068767358182516341592110397097248525600461725422053348614772669788113449423431727189257606198133885615495556522505057720200008468172340293876784438312686006822892954449066381823300068483962081088926180829215260282239581986768093241757165927827341439268683224368358108615871719984195512257364578507684241396776816301871039897778740127884376039153597241339692077810284140338841248170125037386408115778929751842938490243693837045338769393600616783089981208039078211027304375873297515304975032362641308820271632136543613534482604312369412595907266780638336426636789959042800918557457535945016025468689640084389978997921271255779651623387203315763619348937964148058662507991825838918013502871038830733792204568962429459990783115684676589911038727790235883624237564393165816801800072959894683826329431619650537313363472781592588738898215085299817303402158475420959887379318398912338306278406617328600085997840399113795119859946779983603919837676436977977075611738379127373147928927580264369004752650177449089454171153917203647377655894313758252771960575799477783514739633786813197585264624510708300058450829524375211760694037989832859 j.val
  caps := ![cap_adv330B2Span2p82_0_5,cap_adv330B2Span2p82_3_1,cap_adv330B2Span2p82_0_2,cap_adv330B2Span2p82_0_6,cap_adv330B2Span2p82_0_8,cap_adv330B2Span2p82_0_0,cap_adv330B2Span2p82_0_4,cap_adv330B2Span2p82_0_12,cap_adv330B2Span2p82_0_15,cap_adv330B2Span2p82_0_11,cap_adv330B2Span2p82_0_13]
  extra := asRow 0 0

private def leaf_adv330B2Span2p82_3_0 : ReplayLeaf 44 11 := (decodeReplayLeaf 16 3833550739011409506368326085445876444110563279670507928656448591549326405245296341452869951474531036549522381273344076607404235747464071604524924803019110142731131394840588615049217646694779348323956730590994291743071711961494016944407505226457216 (-8830715806639719/2000000000000000:ℚ) true)
private def leaf_adv330B2Span2p82_3_1 : ReplayLeaf 44 11 := (decodeReplayLeaf 16 3757872291533959457301944978696033620940989962603489692194649110169099186106416375271441488338768434433923397274069689563807375062618978063519396640383510376569830385044946608531365171844729187559701691532949578299418021770043863988461617553141890 (-67628030648456425671/15625000000000000000:ℚ) true)
private def leaf_adv330B2Span2p82_3_2 : ReplayLeaf 44 11 := (decodeReplayLeaf 16 3716379243331864791079561079598488902621221598076675421174983704416027372001023515631915109822810360694363910644758439486871319621806138238237225317730330844829329513439657739245497702341569701339453639330674799370998145231621591315698228233068674 (-1672032684528981/390625000000000:ℚ) true)
private def leaf_adv330B2Span2p82_3_3 : ReplayLeaf 44 11 := (decodeReplayLeaf 16 3808102965195470767111703317834477173302562339706747623881669853968859036500668041550386469941729373377576505077965599246375545814877180490382025002387493908598066295970792414335301944359551524245790026284268376166517330836073165505610759585828994 (-43860479762370171/10000000000000000:ℚ) true)
private def leaf_adv330B2Span2p82_3_4 : ReplayLeaf 44 11 := (decodeReplayLeaf 16 3394773874562596913445873703912698499281410924426680953957601784615110355840774727204055276010302422740283412418543939332717254895319969557458300956419843867296415078383474078400823155468927041879438789444803699601605321820851012001794720049799296 (-6109357991281239/1562500000000000:ℚ) true)
private def leaf_adv330B2Span2p82_3_5 : ReplayLeaf 44 11 := (decodeReplayLeaf 16 3241528603129691070268416805471224443882493802829395669329740990429876714023699442856375635862393051844457284609424109511897836117652460152381518984130376166659058938108842367832079130516702160944729715314670565465163495094923069529790879601062018 (-37334862495055497/10000000000000000:ℚ) true)
private def leaf_adv330B2Span2p82_3_6 : ReplayLeaf 44 11 := (decodeReplayLeaf 16 3723410195706571531738699347642024079226809914649237468843307425616855580273459075804338538503614370489516628614987861650083692536451291660972764031400901246252664135189820862819461485162748257008492012291594953516919505760526643466013776256704777 (-5360627107225830339/1250000000000000000:ℚ) true)
private def leaf_adv330B2Span2p82_3_7 : ReplayLeaf 44 11 := (decodeReplayLeaf 16 3749396880532729588398786367736985978008820363917609204539462151646826227323135123175851317660970315585422609637005460961054330139345129366955487979167931436364108825733638431370042148173052433395770626447288522692024219057515553028433803455291526 (-53980402641561903/12500000000000000:ℚ) true)
private def leaf_adv330B2Span2p82_3_8 : ReplayLeaf 44 11 := (decodeReplayLeaf 16 3801533251881613227666346507602390213903416615233788216421746942102419089381805074724340482895742367073839629365668966359036086472093863997551148008343783791949956045082738486558665778286951299732481995338668085891724577793968408473937353258881154 (-2189240606829141/500000000000000:ℚ) true)
private def leaf_adv330B2Span2p82_3_9 : ReplayLeaf 44 11 := (decodeReplayLeaf 16 3656892636323437223855724555304637309525205569034111915679756641430712669367372599110284185987656634815346516693388377634388475505789157228488580727868592835869172576340188636814444242895014421393843769301378975283338601817238819518443663685222534 (-164526909665149797/39062500000000000:ℚ) true)

private def tree_adv330B2Span2p82_3 : ChartTree 44 11 :=
  .split 1 true
    (.split 2 true
      (.split 2 false
        (.split 1 false
          (.split 0 true
            (.split 0 false
              (.split 2 false
                (.split 1 true
                  (.split 2 true
                    (.leaf leaf_adv330B2Span2p82_3_0)
                    (.leaf leaf_adv330B2Span2p82_3_1))
                  (.leaf leaf_adv330B2Span2p82_3_2))
                (.leaf leaf_adv330B2Span2p82_3_3))
              (.leaf leaf_adv330B2Span2p82_3_4))
            (.leaf leaf_adv330B2Span2p82_3_5))
          (.leaf leaf_adv330B2Span2p82_3_6))
        (.leaf leaf_adv330B2Span2p82_3_7))
      (.leaf leaf_adv330B2Span2p82_3_8))
    (.leaf leaf_adv330B2Span2p82_3_9)

private theorem support_adv330B2Span2p82_3 : ∀ j, ((model_adv330B2Span2p82_3.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_adv330B2Span2p82_3_0_valid : leaf_adv330B2Span2p82_3_0.Valid model_adv330B2Span2p82_3 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p82_3) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false) leaf_adv330B2Span2p82_3_0 (by decide +kernel)
private theorem leaf_adv330B2Span2p82_3_1_valid : leaf_adv330B2Span2p82_3_1.Valid model_adv330B2Span2p82_3 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p82_3) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv330B2Span2p82_3_1 (by decide +kernel)
private theorem leaf_adv330B2Span2p82_3_2_valid : leaf_adv330B2Span2p82_3_2.Valid model_adv330B2Span2p82_3 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p82_3) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_adv330B2Span2p82_3_2 (by decide +kernel)
private theorem leaf_adv330B2Span2p82_3_3_valid : leaf_adv330B2Span2p82_3_3.Valid model_adv330B2Span2p82_3 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p82_3) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) leaf_adv330B2Span2p82_3_3 (by decide +kernel)
private theorem leaf_adv330B2Span2p82_3_4_valid : leaf_adv330B2Span2p82_3_4.Valid model_adv330B2Span2p82_3 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p82_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv330B2Span2p82_3_4 (by decide +kernel)
private theorem leaf_adv330B2Span2p82_3_5_valid : leaf_adv330B2Span2p82_3_5.Valid model_adv330B2Span2p82_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p82_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_adv330B2Span2p82_3_5 (by decide +kernel)
private theorem leaf_adv330B2Span2p82_3_6_valid : leaf_adv330B2Span2p82_3_6.Valid model_adv330B2Span2p82_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p82_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_adv330B2Span2p82_3_6 (by decide +kernel)
private theorem leaf_adv330B2Span2p82_3_7_valid : leaf_adv330B2Span2p82_3_7.Valid model_adv330B2Span2p82_3 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p82_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false true) leaf_adv330B2Span2p82_3_7 (by decide +kernel)
private theorem leaf_adv330B2Span2p82_3_8_valid : leaf_adv330B2Span2p82_3_8.Valid model_adv330B2Span2p82_3 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p82_3) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) leaf_adv330B2Span2p82_3_8 (by decide +kernel)
private theorem leaf_adv330B2Span2p82_3_9_valid : leaf_adv330B2Span2p82_3_9.Valid model_adv330B2Span2p82_3 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p82_3) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv330B2Span2p82_3_9 (by decide +kernel)

private theorem valid_adv330B2Span2p82_3 : tree_adv330B2Span2p82_3.Valid model_adv330B2Span2p82_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv330B2Span2p82_3_0_valid,leaf_adv330B2Span2p82_3_1_valid⟩,leaf_adv330B2Span2p82_3_2_valid⟩,leaf_adv330B2Span2p82_3_3_valid⟩,leaf_adv330B2Span2p82_3_4_valid⟩,leaf_adv330B2Span2p82_3_5_valid⟩,leaf_adv330B2Span2p82_3_6_valid⟩,leaf_adv330B2Span2p82_3_7_valid⟩,leaf_adv330B2Span2p82_3_8_valid⟩,leaf_adv330B2Span2p82_3_9_valid⟩

theorem middlePrimal_replay_adv330B2Span2p82_3 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B2Span2p82_3.orders model_adv330B2Span2p82_3.signs := by
    simpa only [model_adv330B2Span2p82_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B2Span2p82_3.orders model_adv330B2Span2p82_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B2Span2p82_3.orders model_adv330B2Span2p82_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B2Span2p82_3.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B2Span2p82_0_5_valid
    · exact cap_adv330B2Span2p82_3_1_valid
    · exact cap_adv330B2Span2p82_0_2_valid
    · exact cap_adv330B2Span2p82_0_6_valid
    · exact cap_adv330B2Span2p82_0_8_valid
    · exact cap_adv330B2Span2p82_0_0_valid
    · exact cap_adv330B2Span2p82_0_4_valid
    · exact cap_adv330B2Span2p82_0_12_valid
    · exact cap_adv330B2Span2p82_0_15_valid
    · exact cap_adv330B2Span2p82_0_11_valid
    · exact cap_adv330B2Span2p82_0_13_valid
  have hExtra : model_adv330B2Span2p82_3.extra.eval (chartPoint p X)≤model_adv330B2Span2p82_3.extra.bound := by
    simp only [model_adv330B2Span2p82_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B2Span2p82_3.signs i (model_adv330B2Span2p82_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B2Span2p82_3 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_adv330B2Span2p82_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B2Span2p82_3 valid_adv330B2Span2p82_3
private def model_adv330B2Span2p82_4 : ChartReplay 128 27 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 170840808387152897202104100799182278432359546432032021900160790447432623378164328148593482476043306872260421321711797219974616018001001164142613938814485022866529955918162633567956339818724832111122817141300333081107269182163095710116984639686811460701675027360094533818493963291949031199277072969256979811456862561110964489727379334601665419796149233764871473879740992104785390085154805619941317552385297749060041123023836457844073441918324714954087396003544116252288572664229182673503290024654715435487109103527981914672123524052736184874291830255678633532550162301640925522460026233559012254828481579707161365190985782932638946830915529928565161740889898082371253472144396174167357369284690833561 j.val
  caps := ![cap_adv330B2Span2p82_0_14,cap_adv330B2Span2p82_0_5,cap_adv330B2Span2p82_0_10,cap_adv330B2Span2p82_0_12,cap_adv330B2Span2p82_0_13,cap_adv330B2Span2p82_0_11,cap_adv330B2Span2p82_0_15]
  extra := asRow 0 0

private def leaf_adv330B2Span2p82_4_0 : ReplayLeaf 27 7 := (decodeReplayLeaf 16 3833456006321986048670095161754758338264184602053910103112713188439879989613665674376799894195478748226924470928411049580996217822297230200548282327978469357576281917420239578398794265026392955406173158043298684487148583853318454822694593198752000 (-27595304937510711/6250000000000000:ℚ) true)
private def leaf_adv330B2Span2p82_4_1 : ReplayLeaf 27 7 := (decodeReplayLeaf 16 3457213578462985809400610797827943418702559077496650754796987729495672691782644852569603803422294626148739373366526703957962333204635980388211698025060283461222832087590614562591300589659440969594189678856141918669243537693804872722059632156315776 (-15554316858849/3906250000000:ℚ) true)
private def leaf_adv330B2Span2p82_4_2 : ReplayLeaf 27 7 := (decodeReplayLeaf 16 3708150939568621477933334473376360630896121297367447962673253801580649877250320694937645154077678351081108094846651705205377217455735860280368697293761890705309494413859234247000375313593386326104965580516652184387422406655200667334393353435930754 (-213546331736894091/50000000000000000:ℚ) true)
private def leaf_adv330B2Span2p82_4_3 : ReplayLeaf 27 7 := (decodeReplayLeaf 16 3765063224161193161297754780252830779059062759589701118365621493896395651968276728333568074842125442923474003617347247541750265804906930069885243887500038263332191767749518259099362938215311456250925041476450632968472325500140686038881784215339142 (-216823813791446079/50000000000000000:ℚ) true)
private def leaf_adv330B2Span2p82_4_4 : ReplayLeaf 27 7 := (decodeReplayLeaf 16 3531275292909776354667442520653941978554702421769433760279287292738545167048279674862949581200723075538434871185843254157322618792104713711526272691907378309647460528257156034652012637928639843024799564196029514826388586189888026005986434007400578 (-40672070034432861/10000000000000000:ℚ) true)
private def leaf_adv330B2Span2p82_4_5 : ReplayLeaf 27 7 := (decodeReplayLeaf 16 3695320273265466939991027799720038710719219775733332824305363764266462025039452112878499833589534451641575912376534450206824350596057296601908623136686335144742771694761617937856917260312861693125531360854486997472154332393786265213407771009085570 (-10640371598177529309/2500000000000000000:ℚ) true)

private def tree_adv330B2Span2p82_4 : ChartTree 27 7 :=
  .split 2 true
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.split 0 false
            (.leaf leaf_adv330B2Span2p82_4_0)
            (.leaf leaf_adv330B2Span2p82_4_1))
          (.leaf leaf_adv330B2Span2p82_4_2))
        (.leaf leaf_adv330B2Span2p82_4_3))
      (.leaf leaf_adv330B2Span2p82_4_4))
    (.leaf leaf_adv330B2Span2p82_4_5)

private theorem support_adv330B2Span2p82_4 : ∀ j, ((model_adv330B2Span2p82_4.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_adv330B2Span2p82_4_0_valid : leaf_adv330B2Span2p82_4_0.Valid model_adv330B2Span2p82_4 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p82_4) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false) leaf_adv330B2Span2p82_4_0 (by decide +kernel)
private theorem leaf_adv330B2Span2p82_4_1_valid : leaf_adv330B2Span2p82_4_1.Valid model_adv330B2Span2p82_4 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p82_4) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_adv330B2Span2p82_4_1 (by decide +kernel)
private theorem leaf_adv330B2Span2p82_4_2_valid : leaf_adv330B2Span2p82_4_2.Valid model_adv330B2Span2p82_4 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p82_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv330B2Span2p82_4_2 (by decide +kernel)
private theorem leaf_adv330B2Span2p82_4_3_valid : leaf_adv330B2Span2p82_4_3.Valid model_adv330B2Span2p82_4 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p82_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv330B2Span2p82_4_3 (by decide +kernel)
private theorem leaf_adv330B2Span2p82_4_4_valid : leaf_adv330B2Span2p82_4_4.Valid model_adv330B2Span2p82_4 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p82_4) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) leaf_adv330B2Span2p82_4_4 (by decide +kernel)
private theorem leaf_adv330B2Span2p82_4_5_valid : leaf_adv330B2Span2p82_4_5.Valid model_adv330B2Span2p82_4 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p82_4) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv330B2Span2p82_4_5 (by decide +kernel)

private theorem valid_adv330B2Span2p82_4 : tree_adv330B2Span2p82_4.Valid model_adv330B2Span2p82_4 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv330B2Span2p82_4_0_valid,leaf_adv330B2Span2p82_4_1_valid⟩,leaf_adv330B2Span2p82_4_2_valid⟩,leaf_adv330B2Span2p82_4_3_valid⟩,leaf_adv330B2Span2p82_4_4_valid⟩,leaf_adv330B2Span2p82_4_5_valid⟩

theorem middlePrimal_replay_adv330B2Span2p82_4 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B2Span2p82_4.orders model_adv330B2Span2p82_4.signs := by
    simpa only [model_adv330B2Span2p82_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B2Span2p82_4.orders model_adv330B2Span2p82_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B2Span2p82_4.orders model_adv330B2Span2p82_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B2Span2p82_4.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B2Span2p82_0_14_valid
    · exact cap_adv330B2Span2p82_0_5_valid
    · exact cap_adv330B2Span2p82_0_10_valid
    · exact cap_adv330B2Span2p82_0_12_valid
    · exact cap_adv330B2Span2p82_0_13_valid
    · exact cap_adv330B2Span2p82_0_11_valid
    · exact cap_adv330B2Span2p82_0_15_valid
  have hExtra : model_adv330B2Span2p82_4.extra.eval (chartPoint p X)≤model_adv330B2Span2p82_4.extra.bound := by
    simp only [model_adv330B2Span2p82_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B2Span2p82_4.signs i (model_adv330B2Span2p82_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B2Span2p82_4 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_adv330B2Span2p82_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B2Span2p82_4 valid_adv330B2Span2p82_4
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (17/5 : ℝ)≤p) (hb : p≤(69/20 : ℝ))
    (i : Fin 5) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 5 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]]]
    let S : Fin 5 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,true],![false,false,true]],![![true,true,true],![true,false,true],![true,true,false]],![![true,true,true],![true,false,true],![false,true,false]],![![true,true,true],![true,false,true],![true,false,false]],![![true,true,true],![true,false,true],![false,false,false]]]
    OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B2Span2p82_0 p ha hb X h
  · exact middlePrimal_replay_adv330B2Span2p82_1 p ha hb X h
  · exact middlePrimal_replay_adv330B2Span2p82_2 p ha hb X h
  · exact middlePrimal_replay_adv330B2Span2p82_3 p ha hb X h
  · exact middlePrimal_replay_adv330B2Span2p82_4 p ha hb X h

#print axioms solution
