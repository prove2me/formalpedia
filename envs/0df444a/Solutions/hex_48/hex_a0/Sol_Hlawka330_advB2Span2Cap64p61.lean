-- Prove2me | solution 1 for Hlawka330.advB2Span2Cap64p61
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:20:21.628544+00:00
-- url     : https://prove2.me/submissions/f1df6d89-c5ea-47f8-b859-0003bdf8b086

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
private def cap_Hlawka330_advB2Span2Cap64p61_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5395607/100000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p61_0_0_valid : cap_Hlawka330_advB2Span2Cap64p61_0_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p61_0_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p61_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7999/4000000:ℚ),(526231/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p61_0_1_valid : cap_Hlawka330_advB2Span2Cap64p61_0_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p61_0_1) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p61_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(526231/50000000:ℚ),(526231/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p61_0_2_valid : cap_Hlawka330_advB2Span2Cap64p61_0_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p61_0_2) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p61_0_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2494671955127/2500000000000:ℚ),(1904949/100000000:ℚ),(525917/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p61_0_3_valid : cap_Hlawka330_advB2Span2Cap64p61_0_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p61_0_3) (p:=(17/5:ℚ)) (caps:=![⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p61_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2445710686377/2500000000000:ℚ),(8367/800000:ℚ),(38042/390625:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p61_0_4_valid : cap_Hlawka330_advB2Span2Cap64p61_0_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p61_0_4) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p61_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(526231/50000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p61_0_5_valid : cap_Hlawka330_advB2Span2Cap64p61_0_5.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p61_0_5) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p61_0_6 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2445710686377/2500000000000:ℚ),(38042/390625:ℚ),(8367/800000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p61_0_6_valid : cap_Hlawka330_advB2Span2Cap64p61_0_6.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p61_0_6) (p:=(17/5:ℚ)) (caps:=![⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p61_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9782842759453/10000000000000:ℚ),(1340793/25000000:ℚ),(38042/390625:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p61_0_7_valid : cap_Hlawka330_advB2Span2Cap64p61_0_7.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p61_0_7) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p61_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(1268841/25000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p61_0_8_valid : cap_Hlawka330_advB2Span2Cap64p61_0_8.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p61_0_8) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p61_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5395607/100000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p61_0_9_valid : cap_Hlawka330_advB2Span2Cap64p61_0_9.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p61_0_9) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p61_0_10 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9782842759453/10000000000000:ℚ),(38042/390625:ℚ),(1340793/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p61_0_10_valid : cap_Hlawka330_advB2Span2Cap64p61_0_10.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p61_0_10) (p:=(17/5:ℚ)) (caps:=![⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p61_0_11 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(19915681/50000000:ℚ),(863841/4000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p61_0_11_valid : cap_Hlawka330_advB2Span2Cap64p61_0_11.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p61_0_11) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p61_0_12 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(19915681/50000000:ℚ),(1268841/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p61_0_12_valid : cap_Hlawka330_advB2Span2Cap64p61_0_12.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p61_0_12) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p61_0_13 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p61_0_13_valid : cap_Hlawka330_advB2Span2Cap64p61_0_13.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p61_0_13) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p61_0_14 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(863841/4000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p61_0_14_valid : cap_Hlawka330_advB2Span2Cap64p61_0_14.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p61_0_14) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p61_0 : ChartReplay 128 60 15 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 37600945963673151798261370606966250949300132664341202099214978367613547703665900247860379994382458885457600540262130412244875948949141714916258533606399533899548918300308248211616897875722427443689648888870068576869069848888897200289730859114631090239961309900003763673650485734548913813605058440961435471480535769683557237776085388983923321502210570560286542675665153201016811015586210517791019469601781814772101221658370005838104408073529578206158444195252868270014670689015792275210377972750946681610319604516397853459002158669121069780890602584832574426725582383161507030367079430980096613500605261824692137796378127175062952708733886978521294856793278812706237172489421751806999506675280615778439145096573358543904148173654023121357548552361645287658115744776897407946662895532081574128743175229296447944584682228969612223308252149487093034372054085316108420377289166109175506550469182660926763865973946988399023250383887221178734315954789120331175951162029327634312396339038244954175755214926878753114815307822725658418504744427486136960741057701216061866892121961216620495652623662904233630996475548157972449485885538926543515790256609221224836063470571362499684873150785989175376607491661557770674591372504839862470619196206613475901657210982142705303089894041167163448219855355621554967485968970546104683096616245369064853036795947851407638997177700863349023074225410069438169384842635880705661895563021631630993060655347454388643809353338753186465366082007561525554591380951442116553472281474554228409306449630311644011331729766291595142946467 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p61_0_0,cap_Hlawka330_advB2Span2Cap64p61_0_1,cap_Hlawka330_advB2Span2Cap64p61_0_2,cap_Hlawka330_advB2Span2Cap64p61_0_3,cap_Hlawka330_advB2Span2Cap64p61_0_4,cap_Hlawka330_advB2Span2Cap64p61_0_5,cap_Hlawka330_advB2Span2Cap64p61_0_6,cap_Hlawka330_advB2Span2Cap64p61_0_7,cap_Hlawka330_advB2Span2Cap64p61_0_8,cap_Hlawka330_advB2Span2Cap64p61_0_9,cap_Hlawka330_advB2Span2Cap64p61_0_10,cap_Hlawka330_advB2Span2Cap64p61_0_11,cap_Hlawka330_advB2Span2Cap64p61_0_12,cap_Hlawka330_advB2Span2Cap64p61_0_13,cap_Hlawka330_advB2Span2Cap64p61_0_14]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p61_0_0 : ReplayLeaf 60 15 := (decodeReplayLeaf 16 3832618675618963760948733427092980432007752690491830174498942046038844058417872764722866353048942014893221114228422981465839245516693345064463708945224861744324898178006714845133100531369250883777372940263564086257537298551294873134218507595710594 (-22071421925804193/5000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_0_1 : ReplayLeaf 60 15 := (decodeReplayLeaf 16 3827975445443718390988032437401599776922758464007929631785005362740245792655110699635391594462483075437839953544671681678350457599466875988804437546839566040652893442004360089178953609911514145816256280724703651444112744144936841093633007047127168 (-27555853228304991/6250000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_0_2 : ReplayLeaf 60 15 := (decodeReplayLeaf 16 3792982955952670590224700413965048842434839959270330331450090162125799598221028260546576062653065173275792343488149658178980819170435864754286417665917313774873599737062753637505862827008740265096855514833701950459883834417700306664490951004545280 (-1092158325948375585831/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_0_3 : ReplayLeaf 60 15 := (decodeReplayLeaf 16 3817277944679663034193071853601763950811886471723565670834409026129435024718349186900042905405557170003823322246900084766302531812164711648738150235629914381356133294859445019402781569673773448946381127343205981002157269481477687541795779018985728 (-2198307700698024651291/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_0_4 : ReplayLeaf 60 15 := (decodeReplayLeaf 16 3714550696655235233975495592277634487153857276020861622708559960265231092275946442620320465747907097734887716033138762497798690245904508687041842542865591498523732327760150694073454400241085752646066394036179205518182630069532401730244751784038530 (-53478720698784657/12500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_0_5 : ReplayLeaf 60 15 := (decodeReplayLeaf 16 3058893615286033413318211676808568524017087981435536780870065794010380891220605682781598445927540871719511512732214117884287895655895666059218860167848255466422024507953700517496817974598642298547193521193311651646700167512638595933766881073029250 (-88078333179770271/25000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_0_6 : ReplayLeaf 60 15 := (decodeReplayLeaf 16 3820194601914625672750318815244079037365512698407249945287932376437152257322663295675086379170119864763572077801341121542755172114013594129228025107766517598589338936449107898981069372579077815830573682846968781282975110139053304707972997417431305 (-3519979776679739301/800000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_0_7 : ReplayLeaf 60 15 := (decodeReplayLeaf 16 3412777643766029372369595612638113638229472572823321127751164964410947754035988479789167234671747207538866534814520842468950770438233354160812670758204008650750019309668344767841606502165661523058689571089537140155803947578813116043153054540247168 (-196536263664872427/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_0_8 : ReplayLeaf 60 15 := (decodeReplayLeaf 16 3756649179730291216365295196725447200571494265370925750808387025395788797453424885614947687998866816634824884589619061843833547292461779773215786356669348360924260995014145413847593568593472600231765767892648094711683410846325689840285579602231808 (-216339265423640427/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_0_9 : ReplayLeaf 60 15 := (decodeReplayLeaf 16 3738192063686216236451134172795875386260491008791008335495068578968365644286702289249548438254522407856407958555025305413945118298766889021238153531784834623260414992250252718040459274605152636876945450937104459159031128386095262533947894596403334 (-538190872423925065743/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_0_10 : ReplayLeaf 60 15 := (decodeReplayLeaf 16 3783952875547737458144864612874171965302279216271858532624889864107267276605887620221147737374919602593586515272835953891925627819101700786914213109518980462285960407408840026398687474359969480567312796040931971601273548798131327696350561254703627 (-217911635417738019/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_0_11 : ReplayLeaf 60 15 := (decodeReplayLeaf 16 3765508600640832665627808713333475551970578941697598706386303249981066351185321710277317351596434224927854802313826681972741109766299436844725457072208266126651297371784025940068861010692182415848434071018864196397008928126970736216969261612466699 (-108424730396773413/25000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_0_12 : ReplayLeaf 60 15 := (decodeReplayLeaf 16 3758358301226549786839086926720074153806148128784881722365367814883448441368790776099189184320289774848941825108685940165796094139810409923409630407633470375899063721527750115514279717217966399269428432765493639258119863059304486367882073426563200 (-21643768521172797/5000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p61_0 : ChartTree 60 15 :=
  .split 2 true
    (.split 1 false
      (.split 1 true
        (.split 2 false
          (.split 0 false
            (.split 1 false
              (.split 0 true
                (.split 2 true
                  (.split 2 false
                    (.split 1 true
                      (.split 1 false
                        (.leaf leaf_Hlawka330_advB2Span2Cap64p61_0_0)
                        (.leaf leaf_Hlawka330_advB2Span2Cap64p61_0_1))
                      (.leaf leaf_Hlawka330_advB2Span2Cap64p61_0_2))
                    (.leaf leaf_Hlawka330_advB2Span2Cap64p61_0_3))
                  (.leaf leaf_Hlawka330_advB2Span2Cap64p61_0_4))
                (.leaf leaf_Hlawka330_advB2Span2Cap64p61_0_5))
              (.leaf leaf_Hlawka330_advB2Span2Cap64p61_0_6))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p61_0_7))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p61_0_8))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p61_0_9))
      (.split 2 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p61_0_10)
        (.leaf leaf_Hlawka330_advB2Span2Cap64p61_0_11)))
    (.leaf leaf_Hlawka330_advB2Span2Cap64p61_0_12)

private theorem support_Hlawka330_advB2Span2Cap64p61_0 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p61_0.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p61_0_0_valid : leaf_Hlawka330_advB2Span2Cap64p61_0_0.Valid model_Hlawka330_advB2Span2Cap64p61_0 ((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_0) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p61_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_0_1_valid : leaf_Hlawka330_advB2Span2Cap64p61_0_1.Valid model_Hlawka330_advB2Span2Cap64p61_0 ((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_0) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p61_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_0_2_valid : leaf_Hlawka330_advB2Span2Cap64p61_0_2.Valid model_Hlawka330_advB2Span2Cap64p61_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p61_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_0_3_valid : leaf_Hlawka330_advB2Span2Cap64p61_0_3.Valid model_Hlawka330_advB2Span2Cap64p61_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p61_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_0_4_valid : leaf_Hlawka330_advB2Span2Cap64p61_0_4.Valid model_Hlawka330_advB2Span2Cap64p61_0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p61_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_0_5_valid : leaf_Hlawka330_advB2Span2Cap64p61_0_5.Valid model_Hlawka330_advB2Span2Cap64p61_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p61_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_0_6_valid : leaf_Hlawka330_advB2Span2Cap64p61_0_6.Valid model_Hlawka330_advB2Span2Cap64p61_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p61_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_0_7_valid : leaf_Hlawka330_advB2Span2Cap64p61_0_7.Valid model_Hlawka330_advB2Span2Cap64p61_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p61_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_0_8_valid : leaf_Hlawka330_advB2Span2Cap64p61_0_8.Valid model_Hlawka330_advB2Span2Cap64p61_0 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p61_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_0_9_valid : leaf_Hlawka330_advB2Span2Cap64p61_0_9.Valid model_Hlawka330_advB2Span2Cap64p61_0 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p61_0_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_0_10_valid : leaf_Hlawka330_advB2Span2Cap64p61_0_10.Valid model_Hlawka330_advB2Span2Cap64p61_0 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p61_0_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_0_11_valid : leaf_Hlawka330_advB2Span2Cap64p61_0_11.Valid model_Hlawka330_advB2Span2Cap64p61_0 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p61_0_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_0_12_valid : leaf_Hlawka330_advB2Span2Cap64p61_0_12.Valid model_Hlawka330_advB2Span2Cap64p61_0 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_0) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p61_0_12 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p61_0 : tree_Hlawka330_advB2Span2Cap64p61_0.Valid model_Hlawka330_advB2Span2Cap64p61_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p61_0_0_valid,leaf_Hlawka330_advB2Span2Cap64p61_0_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p61_0_2_valid⟩,leaf_Hlawka330_advB2Span2Cap64p61_0_3_valid⟩,leaf_Hlawka330_advB2Span2Cap64p61_0_4_valid⟩,leaf_Hlawka330_advB2Span2Cap64p61_0_5_valid⟩,leaf_Hlawka330_advB2Span2Cap64p61_0_6_valid⟩,leaf_Hlawka330_advB2Span2Cap64p61_0_7_valid⟩,leaf_Hlawka330_advB2Span2Cap64p61_0_8_valid⟩,leaf_Hlawka330_advB2Span2Cap64p61_0_9_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p61_0_10_valid,leaf_Hlawka330_advB2Span2Cap64p61_0_11_valid⟩⟩,leaf_Hlawka330_advB2Span2Cap64p61_0_12_valid⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p61_0 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p61_0.orders model_Hlawka330_advB2Span2Cap64p61_0.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p61_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p61_0.orders model_Hlawka330_advB2Span2Cap64p61_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p61_0.orders model_Hlawka330_advB2Span2Cap64p61_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p61_0.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p61_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p61_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p61_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p61_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p61_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p61_0_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p61_0_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p61_0_7_valid
    · exact cap_Hlawka330_advB2Span2Cap64p61_0_8_valid
    · exact cap_Hlawka330_advB2Span2Cap64p61_0_9_valid
    · exact cap_Hlawka330_advB2Span2Cap64p61_0_10_valid
    · exact cap_Hlawka330_advB2Span2Cap64p61_0_11_valid
    · exact cap_Hlawka330_advB2Span2Cap64p61_0_12_valid
    · exact cap_Hlawka330_advB2Span2Cap64p61_0_13_valid
    · exact cap_Hlawka330_advB2Span2Cap64p61_0_14_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p61_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p61_0.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p61_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p61_0.signs i (model_Hlawka330_advB2Span2Cap64p61_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p61_0 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p61_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p61_0 valid_Hlawka330_advB2Span2Cap64p61_0
private def cap_Hlawka330_advB2Span2Cap64p61_1_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3355939925491/5000000000000:ℚ),(38116687/100000000:ℚ),(38116687/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p61_1_4_valid : cap_Hlawka330_advB2Span2Cap64p61_1_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p61_1_4) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p61_1 : ChartReplay 128 79 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 83074335152422736509109795053549811043087633717725440026272765373915839155506655403383949888307636284399950717473329554439468767294922824924157937874789359942605620049891621902602729208748802954691934615068358871496888637947259418509277416184059898177992096530115346654437781528221985365479070468237979040633019090169492464558403441183100504531060221229399204193988838180784123913460448448830112996277683869548577901755228427552895762122617378862657036445015442639373064620272610318476752369178941536058474719459592237489802234824507082674964194467085938544212910876111299555209565373606907890397779636904647385169845819464317441670775881874015054853484959827239964742479520771331140226664745560177791451469067679983902306491929049220490487836041236140439009754030934573295462016344255416230082740200045641329887760886550166554336612664828561879798325887237363331490189404659071412104711784704705262094167891872822477938508858422107344565750311570513229203897117066819470066673130158717016613885078509140317864396135986018974767372856992378051394864080169767066951215035439433971929288931486157303470394021696535370368335989352390666029581346870702055920977021995244411640237289737385143842862679821032546997120031913059228758587811053549007951441106955451830911490874127399305225796297675195131937018746031061104194189943231368141174515844154239992035591886784342172968046896960246881630194850900654458254000571757977303844399273385743624250884298970164844328124573604671771092144418362283074211956573019868230168271011194800203151483158278779378237419398866889232684723587598965840203655744476238377068436244312019535989685692636788278720210027110109012464337380479906513982261597433981944329420166156670274244156198490230206152865590241690170337719178832695056508028049860649679878313908285122529027674780830170981603326738778033722282868781127069642477950530863518034524402725692515059411787503573394145205829443708207576649466845778947274812712404847444808994234101353253665728460282341512960665716775943887099106479756543817522787558828158 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p61_0_0,cap_Hlawka330_advB2Span2Cap64p61_0_8,cap_Hlawka330_advB2Span2Cap64p61_0_9,cap_Hlawka330_advB2Span2Cap64p61_0_12,cap_Hlawka330_advB2Span2Cap64p61_1_4,cap_Hlawka330_advB2Span2Cap64p61_0_11,cap_Hlawka330_advB2Span2Cap64p61_0_13,cap_Hlawka330_advB2Span2Cap64p61_0_14]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p61_1_0 : ReplayLeaf 79 8 := (decodeReplayLeaf 16 3826203707124425145894500769784573875261442616106894890465693435052077830040371778218293149530635058596874091547927753331572489573980287510356097869507807544947869516088561425542192608062613842774179938275991788250666535610565610254830340769554562 (-110172395976780333/25000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_1_1 : ReplayLeaf 79 8 := (decodeReplayLeaf 16 3619484372087834136120091818235399525436349107727827382907410509062318515993553746833001098909673351238719759490530009340995114660816855500379052342485123245285735485378455223091504727516348356629879589964589586636765896878442588186819169938243840 (-26055020578740021/6250000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_1_2 : ReplayLeaf 79 8 := (decodeReplayLeaf 16 3728883723913367677331175653516255145972591329022300265317089749653106798180052029924705832923426552957560317250917619959808733976588908971962769029368742819318492674685616778103182243580214115826694859149974331112103489368524093545638680299872386 (-107370147184612461/25000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_1_3 : ReplayLeaf 79 8 := (decodeReplayLeaf 16 3782850074520105935152821664641266145085327002813878910817766379863433875791909511709004355595890138009859601999890070579037659373168942067602464156774041858908693049477770894011590413954678201494895766934335745430120358977615701682211806965502081 (-217848127278927531/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_1_4 : ReplayLeaf 79 8 := (decodeReplayLeaf 16 3743494307272268533749589802007608822505271121303062286907625303200841591390735594743404921559419543375986175097686606685396464766653165068790579076604647607275533242325484888407490320455253593892245675404172114390070523087702304866242459583578370 (-215581697240276337/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_1_5 : ReplayLeaf 79 8 := (decodeReplayLeaf 16 3074933133300355758849183998476496226359358785344093663464121326937831225692554842973559373800832835262539180747672087572057145748669106202437834014650918323187583847648902094772956020216132152887874094379462695384371453931781910742992675642671233 (-10898624210486129991/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_1_6 : ReplayLeaf 79 8 := (decodeReplayLeaf 16 2942933666572625827626494076621766637405865022082561967868955266532548948987860119635358800645111937844789171697169165453271929182307059182981880866215014629233602151842357289039936295970117834822893408834300742781190109530824963427287539389829249 (-218932737186621340233/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_1_7 : ReplayLeaf 79 8 := (decodeReplayLeaf 16 3831848025060269911824556025819106782633248804562238569423739864531007414680200440700241120981069410005181614364418683586128770167166275664459513080818808720679359942056757170591213120648529493809931519451185085225132752243814224943310388773875843 (-2206698424200270809253/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_1_8 : ReplayLeaf 79 8 := (decodeReplayLeaf 16 3223376001760361894267763955659210758069098468893401751383975743081954413282778466782681614261328841559519428504121361165967184501957191475065177499883680056689573339870601337777796955487616881763296889021082553273859235813657136925323029613314307 (-110159684338664130411/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_1_9 : ReplayLeaf 79 8 := (decodeReplayLeaf 16 2544448383522213944395626823096028272256715327121758476108856137575652331907393258450553000470207003893591004981535087238423365038281849408112394274071595867650959703827949904199663823514744285442565191212906417543071172223226999447391883675238660 (-2199074076458347053/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_1_10 : ReplayLeaf 79 8 := (decodeReplayLeaf 16 3209117104068933288088391554903478274572528977287758085859890929492291483137608134367192011937431949516733322871616373083119789464285487669933464543793695487949415351045108582144362098339675867903628748636287212091557193937104652263654930809405700 (-134825297299843060551/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_1_11 : ReplayLeaf 79 8 := (decodeReplayLeaf 16 1982705857461790346996550460143269486797720376922922320230807024020088245062448808441890829453354018748154629746545557394671698985108722493065158910690790979324662987032101967831538237559468166259827593496086126100579286045344747823513065275052292 (-2192131043991562479819/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_1_12 : ReplayLeaf 79 8 := (decodeReplayLeaf 16 2030163184104783066029490438936665098820879469228431775990743047047930758328365500830032142031308370463917279327383564534214260104169079206534395242179994281474142644100876698380872515911950139495044884101143802021786196717958309150593781127598340 (-1093886930702227393047/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_1_13 : ReplayLeaf 79 8 := (decodeReplayLeaf 16 1619318684209167022959931207528153332699608855503848258009884842152205877782674986018880141495187969977200204762093317201767735510257626931724094724218153637244037227053630553271312503582818877784657029830046505494571920591856419158460357864276228 (-1102528886191935762261/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_1_14 : ReplayLeaf 79 8 := (decodeReplayLeaf 16 3730388559326824959432432023169424753480768435053654045376699607951835658185091733880184439546500790527489883530300903386141393690288914400288091374358671745949569672031152498513979483905041784524238786914793297500966130282341982485966709357133953 (-8593078255129743/2000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_1_15 : ReplayLeaf 79 8 := (decodeReplayLeaf 16 3124423058280395388348223001921491946063176551375867870204784914579727727898491951470191074183972765853844887206861340922410712919235734418556294229933367402305252956698447692229457653044435279801366671098997768835847068476947968915752073765544067 (-521926335102353963181/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_1_16 : ReplayLeaf 79 8 := (decodeReplayLeaf 16 2762398269773521524318015280736978441329687114549827275190268762804999214357879286849068417871756239960890037577688775871993835534636862141362423659476727289601994812216037839879735089738506344849400151772581360276052517195782539234754551355281546 (-538072672177208200701/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_1_17 : ReplayLeaf 79 8 := (decodeReplayLeaf 16 1596087321925014312485917056214637297206755970667355212921863170803346158515320464824585395674800963827894177906966070679781752869410267957884406446388011123644915681515400856668211430139504284952276989886112335512270383331638929229650526495723780 (-2163514612870004119287/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p61_1 : ChartTree 79 8 :=
  .split 2 true
    (.split 0 false
      (.split 1 false
        (.split 2 false
          (.split 0 true
            (.split 1 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p61_1_0)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p61_1_1))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p61_1_2))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p61_1_3))
        (.split 2 false
          (.split 1 true
            (.leaf leaf_Hlawka330_advB2Span2Cap64p61_1_4)
            (.leaf leaf_Hlawka330_advB2Span2Cap64p61_1_5))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p61_1_6)))
      (.split 0 true
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p61_1_7)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p61_1_8))
        (.split 2 false
          (.split 1 false
            (.leaf leaf_Hlawka330_advB2Span2Cap64p61_1_9)
            (.split 1 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p61_1_10)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p61_1_11)))
          (.split 1 false
            (.leaf leaf_Hlawka330_advB2Span2Cap64p61_1_12)
            (.leaf leaf_Hlawka330_advB2Span2Cap64p61_1_13)))))
    (.split 0 false
      (.leaf leaf_Hlawka330_advB2Span2Cap64p61_1_14)
      (.split 0 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p61_1_15)
        (.split 2 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p61_1_16)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p61_1_17))))

private theorem support_Hlawka330_advB2Span2Cap64p61_1 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p61_1.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p61_1_0_valid : leaf_Hlawka330_advB2Span2Cap64p61_1_0.Valid model_Hlawka330_advB2Span2Cap64p61_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p61_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_1_1_valid : leaf_Hlawka330_advB2Span2Cap64p61_1_1.Valid model_Hlawka330_advB2Span2Cap64p61_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p61_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_1_2_valid : leaf_Hlawka330_advB2Span2Cap64p61_1_2.Valid model_Hlawka330_advB2Span2Cap64p61_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p61_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_1_3_valid : leaf_Hlawka330_advB2Span2Cap64p61_1_3.Valid model_Hlawka330_advB2Span2Cap64p61_1 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p61_1_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_1_4_valid : leaf_Hlawka330_advB2Span2Cap64p61_1_4.Valid model_Hlawka330_advB2Span2Cap64p61_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p61_1_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_1_5_valid : leaf_Hlawka330_advB2Span2Cap64p61_1_5.Valid model_Hlawka330_advB2Span2Cap64p61_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p61_1_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_1_6_valid : leaf_Hlawka330_advB2Span2Cap64p61_1_6.Valid model_Hlawka330_advB2Span2Cap64p61_1 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p61_1_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_1_7_valid : leaf_Hlawka330_advB2Span2Cap64p61_1_7.Valid model_Hlawka330_advB2Span2Cap64p61_1 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p61_1_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_1_8_valid : leaf_Hlawka330_advB2Span2Cap64p61_1_8.Valid model_Hlawka330_advB2Span2Cap64p61_1 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p61_1_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_1_9_valid : leaf_Hlawka330_advB2Span2Cap64p61_1_9.Valid model_Hlawka330_advB2Span2Cap64p61_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p61_1_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_1_10_valid : leaf_Hlawka330_advB2Span2Cap64p61_1_10.Valid model_Hlawka330_advB2Span2Cap64p61_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false false).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p61_1_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_1_11_valid : leaf_Hlawka330_advB2Span2Cap64p61_1_11.Valid model_Hlawka330_advB2Span2Cap64p61_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false false).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false false).bisect 1 false true).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p61_1_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_1_12_valid : leaf_Hlawka330_advB2Span2Cap64p61_1_12.Valid model_Hlawka330_advB2Span2Cap64p61_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p61_1_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_1_13_valid : leaf_Hlawka330_advB2Span2Cap64p61_1_13.Valid model_Hlawka330_advB2Span2Cap64p61_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p61_1_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_1_14_valid : leaf_Hlawka330_advB2Span2Cap64p61_1_14.Valid model_Hlawka330_advB2Span2Cap64p61_1 (((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p61_1_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_1_15_valid : leaf_Hlawka330_advB2Span2Cap64p61_1_15.Valid model_Hlawka330_advB2Span2Cap64p61_1 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p61_1_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_1_16_valid : leaf_Hlawka330_advB2Span2Cap64p61_1_16.Valid model_Hlawka330_advB2Span2Cap64p61_1 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p61_1_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_1_17_valid : leaf_Hlawka330_advB2Span2Cap64p61_1_17.Valid model_Hlawka330_advB2Span2Cap64p61_1 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p61_1_17 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p61_1 : tree_Hlawka330_advB2Span2Cap64p61_1.Valid model_Hlawka330_advB2Span2Cap64p61_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p61_1_0_valid,leaf_Hlawka330_advB2Span2Cap64p61_1_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p61_1_2_valid⟩,leaf_Hlawka330_advB2Span2Cap64p61_1_3_valid⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p61_1_4_valid,leaf_Hlawka330_advB2Span2Cap64p61_1_5_valid⟩,leaf_Hlawka330_advB2Span2Cap64p61_1_6_valid⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p61_1_7_valid,leaf_Hlawka330_advB2Span2Cap64p61_1_8_valid⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p61_1_9_valid,⟨leaf_Hlawka330_advB2Span2Cap64p61_1_10_valid,leaf_Hlawka330_advB2Span2Cap64p61_1_11_valid⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p61_1_12_valid,leaf_Hlawka330_advB2Span2Cap64p61_1_13_valid⟩⟩⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p61_1_14_valid,⟨leaf_Hlawka330_advB2Span2Cap64p61_1_15_valid,⟨leaf_Hlawka330_advB2Span2Cap64p61_1_16_valid,leaf_Hlawka330_advB2Span2Cap64p61_1_17_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p61_1 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p61_1.orders model_Hlawka330_advB2Span2Cap64p61_1.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p61_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p61_1.orders model_Hlawka330_advB2Span2Cap64p61_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p61_1.orders model_Hlawka330_advB2Span2Cap64p61_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p61_1.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p61_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p61_0_8_valid
    · exact cap_Hlawka330_advB2Span2Cap64p61_0_9_valid
    · exact cap_Hlawka330_advB2Span2Cap64p61_0_12_valid
    · exact cap_Hlawka330_advB2Span2Cap64p61_1_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p61_0_11_valid
    · exact cap_Hlawka330_advB2Span2Cap64p61_0_13_valid
    · exact cap_Hlawka330_advB2Span2Cap64p61_0_14_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p61_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p61_1.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p61_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p61_1.signs i (model_Hlawka330_advB2Span2Cap64p61_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p61_1 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p61_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p61_1 valid_Hlawka330_advB2Span2Cap64p61_1
private def model_Hlawka330_advB2Span2Cap64p61_2 : ChartReplay 128 112 12 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 14790040224919746683806492447001356153564158967614723415619301131697246384547969267005922917105805351082553057560704429849941506105310227348553971863284700133873387928734729536950904117144698124556380799252001174135823428149323061832554263061612390920439715396130421148540457588430351499425393018532215015400728168534800154194803133779336052806455641781786087778522630004710885885925378452496907024209241627832666920944737111384112461856987307366735346534252410972944477023085953441133897319388758784839654968470824678171182023055063821055663145348916194838902073397638901268505996603724439042619256742084014231888371185869930939897382636432902838839001475352477709775919245635673843533211190562430652339282699016226716477854594746662830360325978671023505970722079097432923383376811055075219591470923787233201588762894814018769273660177831879240235724515804642700437688864727669976324636070585353815157187098589193268770258835290661355505309583373964003653886045329684040200155489731833262361135013009191236898802738478544202541370428405412693566415888740068992842164731994786728408686170995431924951063383962190985610290375271306873784785056432276322709521092261464151884428259562023623276759539262617517196814709390237784179189336933189547767192120630638175804113103216155410317662303568681872893552954825920585756419841598788548011242827348362223819969609240917029966557625231382384215314673245144933487156237824274052348936315391927929938522662512687073288509551953136432246778964838861103331979427401048079132978456725020514006037978563594857368362201212156861293390602532198672229955949166835038294368078737802048104622864467539794302033311830577138282992733504270079645208324051903927344606929932674358696174819278526872559728333188557032882075464324320008127371713502274085761192533835178046363217437728108019978718868189289604012429739273708303723983888653962049112088566470889438698585718085365637983341242828796620120970027859978060520620775688794602921278418231475614885351365229760526178399453873933833812755604153131843509368650334543936270074923110428968187684530819451123032619769443496934311802595107068578465127392234166030100995233900163856067961148435431357529649174614780707639916296675781528396722012328219669590713145851218650695016993544140093987677172038892746711330061417532796946030757526470161806187061983045980145479197106921987145137046250223506647620863060486138992912453542845974103843263517445048742554113433317376377459163960343848519154478665787762709708472763224193382612059775095769692524470655531818103553137499852890745674626677925424852823790976038431414795940240330830529539464340107159245252942096700169808917245502720986957157328098707541826860910627279099720665939610831528239660191771572311201591591258815711890200635681117071044438627804150961630989806536502318083224070551325559038267169994657900525617216429296587415229784481404912563476968811321965076 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p61_0_5,cap_Hlawka330_advB2Span2Cap64p61_0_2,cap_Hlawka330_advB2Span2Cap64p61_0_4,cap_Hlawka330_advB2Span2Cap64p61_0_10,cap_Hlawka330_advB2Span2Cap64p61_0_0,cap_Hlawka330_advB2Span2Cap64p61_0_8,cap_Hlawka330_advB2Span2Cap64p61_0_9,cap_Hlawka330_advB2Span2Cap64p61_0_12,cap_Hlawka330_advB2Span2Cap64p61_1_4,cap_Hlawka330_advB2Span2Cap64p61_0_11,cap_Hlawka330_advB2Span2Cap64p61_0_13,cap_Hlawka330_advB2Span2Cap64p61_0_14]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p61_2_0 : ReplayLeaf 112 12 := (decodeReplayLeaf 16 3833353824210188502358272833139000413713325721865413709969083830593727048190044386138004010528260289128901600577933199161627680280307532218443214541392805209468130806836019590897487140298227371460845514671467453810153934358864483958703460795744512 (-220756555314327/50000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_2_1 : ReplayLeaf 112 12 := (decodeReplayLeaf 16 3776082170105389644566429711853116969688687965589724926726884019285480004691557080132189793451536637333546878978331326273040020642786828213472243848546399920519696441393242425371532515695158186924346542002541477278097875650671175357832270706049280 (-217458377164303833/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_2_2 : ReplayLeaf 112 12 := (decodeReplayLeaf 16 3788041853070181744643806393221156276472334911065203404791767433188505685597053113644662923253645919270252037459610720719686070183481695254208375755780025022265740321598575946786673658875721363972362328363263809252502756701760635394654578288865408 (-218147114802091461/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_2_3 : ReplayLeaf 112 12 := (decodeReplayLeaf 16 3799710044825916939531861261354155638106972209985556453767101332015746708140690031581325179932785001244303541551809162321338799810021821343732649486260578699358159839679029838716033944263983722303044310121372460910722441078100815466259939342090500 (-54704766466425243/12500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_2_4 : ReplayLeaf 112 12 := (decodeReplayLeaf 16 3825453711782314344146910250759314230778764105956304847380572919218609726033780673152670277812882633654944335139062678628739127805373263600037174328452118783708793914745885347390962042312880897503444225366382732955226123270640636125194481319739652 (-220301599276459797/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_2_5 : ReplayLeaf 112 12 := (decodeReplayLeaf 16 3681565930681769188353375036536080918083774387459585353420736038325334193535520419833525408285288722144519116973831005091136424443890480309598137130545834134938658962945154000280507419402376344859345451578537231293056561870405951008457856961151236 (-53003835170971911/12500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_2_6 : ReplayLeaf 112 12 := (decodeReplayLeaf 16 3771764500525443303046803144506377561922323188985060444035227594287259038747986308093006926617358252203249765667640003415267593083321802662261286076823107735872459239203454285954902192164518292814445222661557379461319044250643109838801948261351554 (-27151216045726143/6250000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_2_7 : ReplayLeaf 112 12 := (decodeReplayLeaf 16 3232629095991757631999138390277805128426095368290286567030971252639349181292917557310918380115780731581213223112968430778638951190254222677883633365855776912293808522352897892325948502524482358756644638651626640934053067229283700315905075180663046 (-10976220844707072621/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_2_8 : ReplayLeaf 112 12 := (decodeReplayLeaf 16 3783532139465181519625318809747282095850465183423282911782743921536492804353728288422024946555429044433078796952414580589965065445061899507268106630408119208214774943409307044098406648774119033418167801405698810111867060613726430782743391700975878 (-27235926128770713/6250000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_2_9 : ReplayLeaf 112 12 := (decodeReplayLeaf 16 3042774497849419255349841499121762382682021785500895769429887347534013784000053897502795009973032857829364490979983101056002124905525463069096506618148721269107601365956398522091571132732844064756154456659829006110119295077265968749115398004527366 (-11015270450028984183/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_2_10 : ReplayLeaf 112 12 := (decodeReplayLeaf 16 2666561919773779350591483741875230470826234849700834462217519232878211427191224108509286598659059957020650809589571574593028746672090263059769889001916751567877877772166909305731690338709471367678370097234537785777137986643095512887097638582014081 (-54759451512680165493/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_2_11 : ReplayLeaf 112 12 := (decodeReplayLeaf 16 3787300635543944672943234966322334761763915705901914510402500581449960386902281117908547882306434596227777637156536222850720726454022880872642475630480917905213144615513139431639730983122527168598175033998796279111803534466076603968556927011979527 (-54526107396871167/12500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_2_12 : ReplayLeaf 112 12 := (decodeReplayLeaf 16 2799470033702645979455037404211571459751830625808516021107573875455258594215725114000363255550753114243451189995504207952005290365276205500332024398191144953156300883881552591459631446713960823987198718169152442364860577723797716078322387929989384 (-2197386034200665176503/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_2_13 : ReplayLeaf 112 12 := (decodeReplayLeaf 16 2823646795408111015997660570506563980079606437183561913199658449357072995423070059559642297245651076367829478121998667133513219642779238229094556676301927238138619996980946826744203688251744182892370975082087677326248351308622476468608965748809859 (-10576837225193494809/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_2_14 : ReplayLeaf 112 12 := (decodeReplayLeaf 16 2033639173144166924186010608280160121223668930133025720321001122203787828195038272258447951795898570215305978385734144330530685102775962886430522720916977478249226293456093730412555417860920522761418552000512917259667684271358555748040820089397512 (-542629768176342809367/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_2_15 : ReplayLeaf 112 12 := (decodeReplayLeaf 16 3644738018124208858147471136434289461656696267306514643998421632149018574017311431510160506316140079308317409166354455687562084034946497702241355619764679572817423567713226703716499635566986477186352768343305518739350567300550888711361813538078983 (-11015903695819775247/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_2_16 : ReplayLeaf 112 12 := (decodeReplayLeaf 16 2313973752176791854370992958311312607572703610683450220195980302406837808749466101065002547753375801534363435228829283073086692349648396592110396956360275718097814553378889041720130498378073918847647233650008659443381190935989076149874882015518984 (-55166829852147849621/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_2_17 : ReplayLeaf 112 12 := (decodeReplayLeaf 16 1795121249389083550745150776956836463494140577753011078043602503507931724293509949743145647818247865511749499881768562490135538543078129239230567801506513315278161303349823910125472383545751337416989006610725632146952149504651448778539656546320648 (-1083524097104234246559/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_2_18 : ReplayLeaf 112 12 := (decodeReplayLeaf 16 3828087759811821757495464985157181194722363956169567548008892442378792828572894431354562619134892204931224185981694968221952083928915366050228520040364986382744766876052185464961841827681576596335931685797249324372665755341203193472759407782068486 (-55113323301861957/12500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_2_19 : ReplayLeaf 112 12 := (decodeReplayLeaf 16 2748470428579911972994359083689390550655506686293213875194886854095992212608319860377045670907190161802055960549972914118087095845402796576264139179143141302336171618177834797062883268533808952549575349667719541024778626207412576992801189342585094 (-214930590958353/50000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_2_20 : ReplayLeaf 112 12 := (decodeReplayLeaf 16 2041568041384282605258664328839968056724940394700371150210954735774543116431705585517144398855615101281253402949616452193625474556009939244281372553471766828684892113028356495316713213332218076487494131065667692037937554754971420320031079564374144 (-27580751525735705811/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_2_21 : ReplayLeaf 112 12 := (decodeReplayLeaf 16 2025960094975970905692666161276006231022979334702809700132371658366525187397551381553035612142920730300488450325082269011035433732098016837964128935232565807407986812778651160270035831977833613840214918583199007952112488873859244390200292119232774 (-220670356388134564263/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_2_22 : ReplayLeaf 112 12 := (decodeReplayLeaf 16 1401799562108996620270793179151195866507685801355201232481779153423325532493610651841687997404225540925922344782392429249738887157364626316179313364163261749189353770152972935661356389529680436449886328615012215650118506683692885859415626297065600 (-54253136397710297211/12500000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p61_2 : ChartTree 112 12 :=
  .split 2 true
    (.split 0 false
      (.split 1 false
        (.split 2 false
          (.split 0 true
            (.split 1 true
              (.split 2 false
                (.split 1 false
                  (.split 0 false
                    (.split 2 true
                      (.leaf leaf_Hlawka330_advB2Span2Cap64p61_2_0)
                      (.leaf leaf_Hlawka330_advB2Span2Cap64p61_2_1))
                    (.leaf leaf_Hlawka330_advB2Span2Cap64p61_2_2))
                  (.leaf leaf_Hlawka330_advB2Span2Cap64p61_2_3))
                (.leaf leaf_Hlawka330_advB2Span2Cap64p61_2_4))
              (.leaf leaf_Hlawka330_advB2Span2Cap64p61_2_5))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p61_2_6))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p61_2_7))
        (.split 2 false
          (.split 1 true
            (.leaf leaf_Hlawka330_advB2Span2Cap64p61_2_8)
            (.leaf leaf_Hlawka330_advB2Span2Cap64p61_2_9))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p61_2_10)))
      (.split 1 false
        (.split 2 false
          (.split 0 true
            (.leaf leaf_Hlawka330_advB2Span2Cap64p61_2_11)
            (.leaf leaf_Hlawka330_advB2Span2Cap64p61_2_12))
          (.split 0 true
            (.leaf leaf_Hlawka330_advB2Span2Cap64p61_2_13)
            (.leaf leaf_Hlawka330_advB2Span2Cap64p61_2_14)))
        (.split 0 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p61_2_15)
          (.split 2 false
            (.leaf leaf_Hlawka330_advB2Span2Cap64p61_2_16)
            (.leaf leaf_Hlawka330_advB2Span2Cap64p61_2_17)))))
    (.split 1 false
      (.split 0 false
        (.split 1 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p61_2_18)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p61_2_19))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p61_2_20))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p61_2_21)
        (.leaf leaf_Hlawka330_advB2Span2Cap64p61_2_22)))

private theorem support_Hlawka330_advB2Span2Cap64p61_2 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p61_2.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p61_2_0_valid : leaf_Hlawka330_advB2Span2Cap64p61_2_0.Valid model_Hlawka330_advB2Span2Cap64p61_2 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_2) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p61_2_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_2_1_valid : leaf_Hlawka330_advB2Span2Cap64p61_2_1.Valid model_Hlawka330_advB2Span2Cap64p61_2 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_2) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p61_2_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_2_2_valid : leaf_Hlawka330_advB2Span2Cap64p61_2_2.Valid model_Hlawka330_advB2Span2Cap64p61_2 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_2) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p61_2_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_2_3_valid : leaf_Hlawka330_advB2Span2Cap64p61_2_3.Valid model_Hlawka330_advB2Span2Cap64p61_2 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_2) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p61_2_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_2_4_valid : leaf_Hlawka330_advB2Span2Cap64p61_2_4.Valid model_Hlawka330_advB2Span2Cap64p61_2 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p61_2_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_2_5_valid : leaf_Hlawka330_advB2Span2Cap64p61_2_5.Valid model_Hlawka330_advB2Span2Cap64p61_2 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p61_2_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_2_6_valid : leaf_Hlawka330_advB2Span2Cap64p61_2_6.Valid model_Hlawka330_advB2Span2Cap64p61_2 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p61_2_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_2_7_valid : leaf_Hlawka330_advB2Span2Cap64p61_2_7.Valid model_Hlawka330_advB2Span2Cap64p61_2 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p61_2_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_2_8_valid : leaf_Hlawka330_advB2Span2Cap64p61_2_8.Valid model_Hlawka330_advB2Span2Cap64p61_2 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p61_2_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_2_9_valid : leaf_Hlawka330_advB2Span2Cap64p61_2_9.Valid model_Hlawka330_advB2Span2Cap64p61_2 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p61_2_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_2_10_valid : leaf_Hlawka330_advB2Span2Cap64p61_2_10.Valid model_Hlawka330_advB2Span2Cap64p61_2 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p61_2_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_2_11_valid : leaf_Hlawka330_advB2Span2Cap64p61_2_11.Valid model_Hlawka330_advB2Span2Cap64p61_2 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p61_2_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_2_12_valid : leaf_Hlawka330_advB2Span2Cap64p61_2_12.Valid model_Hlawka330_advB2Span2Cap64p61_2 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p61_2_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_2_13_valid : leaf_Hlawka330_advB2Span2Cap64p61_2_13.Valid model_Hlawka330_advB2Span2Cap64p61_2 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p61_2_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_2_14_valid : leaf_Hlawka330_advB2Span2Cap64p61_2_14.Valid model_Hlawka330_advB2Span2Cap64p61_2 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p61_2_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_2_15_valid : leaf_Hlawka330_advB2Span2Cap64p61_2_15.Valid model_Hlawka330_advB2Span2Cap64p61_2 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p61_2_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_2_16_valid : leaf_Hlawka330_advB2Span2Cap64p61_2_16.Valid model_Hlawka330_advB2Span2Cap64p61_2 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p61_2_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_2_17_valid : leaf_Hlawka330_advB2Span2Cap64p61_2_17.Valid model_Hlawka330_advB2Span2Cap64p61_2 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p61_2_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_2_18_valid : leaf_Hlawka330_advB2Span2Cap64p61_2_18.Valid model_Hlawka330_advB2Span2Cap64p61_2 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p61_2_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_2_19_valid : leaf_Hlawka330_advB2Span2Cap64p61_2_19.Valid model_Hlawka330_advB2Span2Cap64p61_2 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p61_2_19 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_2_20_valid : leaf_Hlawka330_advB2Span2Cap64p61_2_20.Valid model_Hlawka330_advB2Span2Cap64p61_2 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p61_2_20 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_2_21_valid : leaf_Hlawka330_advB2Span2Cap64p61_2_21.Valid model_Hlawka330_advB2Span2Cap64p61_2 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p61_2_21 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_2_22_valid : leaf_Hlawka330_advB2Span2Cap64p61_2_22.Valid model_Hlawka330_advB2Span2Cap64p61_2 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p61_2_22 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p61_2 : tree_Hlawka330_advB2Span2Cap64p61_2.Valid model_Hlawka330_advB2Span2Cap64p61_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p61_2_0_valid,leaf_Hlawka330_advB2Span2Cap64p61_2_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p61_2_2_valid⟩,leaf_Hlawka330_advB2Span2Cap64p61_2_3_valid⟩,leaf_Hlawka330_advB2Span2Cap64p61_2_4_valid⟩,leaf_Hlawka330_advB2Span2Cap64p61_2_5_valid⟩,leaf_Hlawka330_advB2Span2Cap64p61_2_6_valid⟩,leaf_Hlawka330_advB2Span2Cap64p61_2_7_valid⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p61_2_8_valid,leaf_Hlawka330_advB2Span2Cap64p61_2_9_valid⟩,leaf_Hlawka330_advB2Span2Cap64p61_2_10_valid⟩⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p61_2_11_valid,leaf_Hlawka330_advB2Span2Cap64p61_2_12_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p61_2_13_valid,leaf_Hlawka330_advB2Span2Cap64p61_2_14_valid⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p61_2_15_valid,⟨leaf_Hlawka330_advB2Span2Cap64p61_2_16_valid,leaf_Hlawka330_advB2Span2Cap64p61_2_17_valid⟩⟩⟩⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p61_2_18_valid,leaf_Hlawka330_advB2Span2Cap64p61_2_19_valid⟩,leaf_Hlawka330_advB2Span2Cap64p61_2_20_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p61_2_21_valid,leaf_Hlawka330_advB2Span2Cap64p61_2_22_valid⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p61_2 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p61_2.orders model_Hlawka330_advB2Span2Cap64p61_2.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p61_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p61_2.orders model_Hlawka330_advB2Span2Cap64p61_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p61_2.orders model_Hlawka330_advB2Span2Cap64p61_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p61_2.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p61_0_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p61_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p61_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p61_0_10_valid
    · exact cap_Hlawka330_advB2Span2Cap64p61_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p61_0_8_valid
    · exact cap_Hlawka330_advB2Span2Cap64p61_0_9_valid
    · exact cap_Hlawka330_advB2Span2Cap64p61_0_12_valid
    · exact cap_Hlawka330_advB2Span2Cap64p61_1_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p61_0_11_valid
    · exact cap_Hlawka330_advB2Span2Cap64p61_0_13_valid
    · exact cap_Hlawka330_advB2Span2Cap64p61_0_14_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p61_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p61_2.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p61_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p61_2.signs i (model_Hlawka330_advB2Span2Cap64p61_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p61_2 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p61_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p61_2 valid_Hlawka330_advB2Span2Cap64p61_2
private def cap_Hlawka330_advB2Span2Cap64p61_3_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p61_3_4_valid : cap_Hlawka330_advB2Span2Cap64p61_3_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p61_3_4) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p61_3 : ChartReplay 128 22 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 88021279191088704426571905123050060252166147437527627077053414907149859507488697479376493304384009393594635593894626552457501152708732216829415000834204579641484603496187822238274477352258070059872528487838189050302040146765656653862682104392524161820244555221486712596127763857641926195024606846289152710827205041500782149029837057098667855016712761743899416129799946610690283439515116768073212635029914186144780949310990541940789089474895472582293816815554805078652905719270329860383174365821151271536503303889112558086441787252581757837672108498917348656597524650295 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p61_0_9,cap_Hlawka330_advB2Span2Cap64p61_0_0,cap_Hlawka330_advB2Span2Cap64p61_0_8,cap_Hlawka330_advB2Span2Cap64p61_0_11,cap_Hlawka330_advB2Span2Cap64p61_3_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p61_3_0 : ReplayLeaf 22 5 := (decodeReplayLeaf 16 3828941760550926396464860688541242905207716669710231981052899772495193067679718593493883824886224434909109602739443865666306706254177395058531628469497861771596877821485769446636980095107346675402519433238265645162212933640450617610232771911287040 (-220502473059351129/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_3_1 : ReplayLeaf 22 5 := (decodeReplayLeaf 16 3461162657916996396267878828904585999964519342532291961192957644655420592946646241953093734304584039139938152294065023179218260274999643437709230414665388718667803298686748862834527574726250705192261630630066564189388319391358179065040065049411840 (-5348363008291483479/1250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_3_2 : ReplayLeaf 22 5 := (decodeReplayLeaf 16 3812214317031968663274823211807020002019671075615578113339590699280644093198722158391736953810473927804309534111439588378622505046413751673499508198258403319193941122487908847253898439656690276302356542058434303034236546873323166329100149284339968 (-2195391690610947440289/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p61_3_3 : ReplayLeaf 22 5 := (decodeReplayLeaf 16 3819355005128573143943349873157868023083126518679838024768101072018968282445651910436780072484233154930303365203943376575895842229154024792943339634561230579135935592574171218108510830692572799075941870469687096045725617532368788480721600262897923 (-43990076909356227/10000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p61_3 : ChartTree 22 5 :=
  .split 0 false
    (.split 1 false
      (.split 1 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p61_3_0)
        (.leaf leaf_Hlawka330_advB2Span2Cap64p61_3_1))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p61_3_2))
    (.leaf leaf_Hlawka330_advB2Span2Cap64p61_3_3)

private theorem support_Hlawka330_advB2Span2Cap64p61_3 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p61_3.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p61_3_0_valid : leaf_Hlawka330_advB2Span2Cap64p61_3_0.Valid model_Hlawka330_advB2Span2Cap64p61_3 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p61_3_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_3_1_valid : leaf_Hlawka330_advB2Span2Cap64p61_3_1.Valid model_Hlawka330_advB2Span2Cap64p61_3 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p61_3_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_3_2_valid : leaf_Hlawka330_advB2Span2Cap64p61_3_2.Valid model_Hlawka330_advB2Span2Cap64p61_3 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_3) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p61_3_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p61_3_3_valid : leaf_Hlawka330_advB2Span2Cap64p61_3_3.Valid model_Hlawka330_advB2Span2Cap64p61_3 ((tailRatioRanges (1:ℚ)).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p61_3) (R:=(tailRatioRanges (1:ℚ)).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p61_3_3 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p61_3 : tree_Hlawka330_advB2Span2Cap64p61_3.Valid model_Hlawka330_advB2Span2Cap64p61_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p61_3_0_valid,leaf_Hlawka330_advB2Span2Cap64p61_3_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p61_3_2_valid⟩,leaf_Hlawka330_advB2Span2Cap64p61_3_3_valid⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p61_3 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p61_3.orders model_Hlawka330_advB2Span2Cap64p61_3.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p61_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p61_3.orders model_Hlawka330_advB2Span2Cap64p61_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p61_3.orders model_Hlawka330_advB2Span2Cap64p61_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p61_3.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p61_0_9_valid
    · exact cap_Hlawka330_advB2Span2Cap64p61_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p61_0_8_valid
    · exact cap_Hlawka330_advB2Span2Cap64p61_0_11_valid
    · exact cap_Hlawka330_advB2Span2Cap64p61_3_4_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p61_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p61_3.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p61_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p61_3.signs i (model_Hlawka330_advB2Span2Cap64p61_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p61_3 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p61_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p61_3 valid_Hlawka330_advB2Span2Cap64p61_3
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (17/5 : ℝ)≤p) (hb : p≤(69/20 : ℝ))
    (i : Fin 4) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 4 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 4 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![false,false,false]],![![true,true,true],![false,false,true],![true,true,true]],![![true,true,true],![false,false,true],![true,false,true]],![![true,true,true],![false,false,true],![false,true,true]]]
    OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p61_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p61_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p61_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p61_3 p ha hb X h

#print axioms solution
