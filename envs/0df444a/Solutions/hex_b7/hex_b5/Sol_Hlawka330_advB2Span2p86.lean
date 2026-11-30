-- Prove2me | solution 1 for Hlawka330.advB2Span2p86
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:06:42.417465+00:00
-- url     : https://prove2.me/submissions/c524f99a-d913-428d-a051-a43a514fc6cd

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
private def cap_adv330B2Span2p86_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5395607/100000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_adv330B2Span2p86_0_0_valid : cap_adv330B2Span2p86_0_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span2p86_0_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span2p86_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(526231/50000000:ℚ),(526231/50000000:ℚ)⟩⟩

private theorem cap_adv330B2Span2p86_0_1_valid : cap_adv330B2Span2p86_0_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span2p86_0_1) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span2p86_0_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2445710686377/2500000000000:ℚ),(38042/390625:ℚ),(8367/800000:ℚ)⟩⟩

private theorem cap_adv330B2Span2p86_0_2_valid : cap_adv330B2Span2p86_0_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span2p86_0_2) (p:=(17/5:ℚ)) (caps:=![⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span2p86_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9782842759453/10000000000000:ℚ),(1340793/25000000:ℚ),(38042/390625:ℚ)⟩⟩

private theorem cap_adv330B2Span2p86_0_3_valid : cap_adv330B2Span2p86_0_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span2p86_0_3) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span2p86_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2445710686377/2500000000000:ℚ),(8367/800000:ℚ),(38042/390625:ℚ)⟩⟩

private theorem cap_adv330B2Span2p86_0_4_valid : cap_adv330B2Span2p86_0_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span2p86_0_4) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span2p86_0_5 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9782842759453/10000000000000:ℚ),(38042/390625:ℚ),(1340793/25000000:ℚ)⟩⟩

private theorem cap_adv330B2Span2p86_0_5_valid : cap_adv330B2Span2p86_0_5.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span2p86_0_5) (p:=(17/5:ℚ)) (caps:=![⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span2p86_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(1268841/25000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_adv330B2Span2p86_0_6_valid : cap_adv330B2Span2p86_0_6.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span2p86_0_6) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span2p86_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5395607/100000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_adv330B2Span2p86_0_7_valid : cap_adv330B2Span2p86_0_7.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span2p86_0_7) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span2p86_0_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(19915681/50000000:ℚ),(1268841/25000000:ℚ)⟩⟩

private theorem cap_adv330B2Span2p86_0_8_valid : cap_adv330B2Span2p86_0_8.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span2p86_0_8) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span2p86_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(863841/4000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_adv330B2Span2p86_0_9_valid : cap_adv330B2Span2p86_0_9.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span2p86_0_9) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span2p86_0_10 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(19915681/50000000:ℚ),(863841/4000000:ℚ)⟩⟩

private theorem cap_adv330B2Span2p86_0_10_valid : cap_adv330B2Span2p86_0_10.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span2p86_0_10) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B2Span2p86_0 : ChartReplay 128 59 11 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 483866895916523710701320251240827492237648637877788878256401734147486926425771388491788761051587026387257476149230093316541500109661858155214569874673414226595986111210177868144349349665170071685129599317381956845721511863466467951795570274512492085098914027707515763916736345019539720921489373140159916020055921797797894377798613973956305164320232030223745735544285019031389314662738507442970970085035029416139584264147367754008517619166040917265171201618718618814339187707252807546344000246949321899812765785630782769069160119242106180163945301393168584971078765368502194349921020767473677357886231856425547668548273689742602862304461266827776962922393387210952110516832534828212159679625618123180056997293899507999264474590130197440045436158118131084975201624358267067721514244774533378008834665714428256520359582654623024632357905987402967699495344192132191146682690692769132496747088226485984823689890584281390114455938144217062456407938042083627685149336597803811569848778264616849540207329519419014189991363210547730854657126462106106491980092465872128684121068394889828027174548774930756567350917347351350438727168080116425195419845566959344762944862056719730026348924240100729983892741234142367866354885647126479895302960898296492813778706227810024870075467943958994145887345576319353128910549665706524457616086824321907936117350987867869457492081054866510278810495071011692568274378337435701377839602365716119200990957735533259482508859088374786972748527932122735260515484095910758243513799966857526264642498713371861 j.val
  caps := ![cap_adv330B2Span2p86_0_0,cap_adv330B2Span2p86_0_1,cap_adv330B2Span2p86_0_2,cap_adv330B2Span2p86_0_3,cap_adv330B2Span2p86_0_4,cap_adv330B2Span2p86_0_5,cap_adv330B2Span2p86_0_6,cap_adv330B2Span2p86_0_7,cap_adv330B2Span2p86_0_8,cap_adv330B2Span2p86_0_9,cap_adv330B2Span2p86_0_10]
  extra := asRow 0 0

private def leaf_adv330B2Span2p86_0_0 : ReplayLeaf 59 11 := (decodeReplayLeaf 16 3831185234844413905360813678429178355604702618097790856899060297181169474299716988204467082225805784323494090629496937949017974037825759342868317430154281570616831308088414306732435640885763554999407797069354484556914915566352805703699616765509888 (-55157918462323827/12500000000000000:ℚ) true)
private def leaf_adv330B2Span2p86_0_1 : ReplayLeaf 59 11 := (decodeReplayLeaf 16 3788970035469852257811800676492709781707983503173987674945801228749377960067851767586795976042452200921982712335345983859426295163213038868561365886774098878751766499312305520010681970130185802924917681383230747658266714574744705708720730643816576 (-43640113505072433/10000000000000000:ℚ) true)
private def leaf_adv330B2Span2p86_0_2 : ReplayLeaf 59 11 := (decodeReplayLeaf 16 3711479711351854620368926096836343490466400350362857042152010643329473792200453491231457718750731586880016984702832037939539248471609351632305394626941438406794425954012839202546290691411114866499564192548478924787748437879257408350464082965516416 (-213738026647244793/50000000000000000:ℚ) true)
private def leaf_adv330B2Span2p86_0_3 : ReplayLeaf 59 11 := (decodeReplayLeaf 16 3762927427882023763413277047570211954937508482387815989173858866240794220554970677534703741171719791971179215375488196958467029906969707535130157822890826422590451369292210969806705014952909329148075767597068785585175780214832635585901208759529602 (-3385950286860981/781250000000000:ℚ) true)
private def leaf_adv330B2Span2p86_0_4 : ReplayLeaf 59 11 := (decodeReplayLeaf 16 3801660699516848171564270663848442411504475735305214867165834407515666713477350951364490329893668115253178015586354061108179947561512781169607965119642251045191499042763016163963400125585873781062418063096738528162013922514975915530535920618987650 (-109465701260909691/25000000000000000:ℚ) true)
private def leaf_adv330B2Span2p86_0_5 : ReplayLeaf 59 11 := (decodeReplayLeaf 16 3509457679920050112007209359128392072660572559074646304182685751453006096268118103605512809126178996403418587358041693582778944399564555050555908538970810243399206401167671449230900329048519442414923712956459437317951345093816459280250766350708866 (-12631494384150609/3125000000000000:ℚ) true)
private def leaf_adv330B2Span2p86_0_6 : ReplayLeaf 59 11 := (decodeReplayLeaf 16 3713555834111235459872576319502061155460593193630969520738518960766523735981706289002549072932162490846851616117949654822495528649374638283276122291936147567658080956457872981811417167116711809999745225420481214356990312462321576447281666096660743 (-267321984160776849219/62500000000000000000:ℚ) true)
private def leaf_adv330B2Span2p86_0_7 : ReplayLeaf 59 11 := (decodeReplayLeaf 16 3668570595678439327672305343158996556049844390397414090783337281838230991401923691925745089275596670148397158217432232211553340505485596335593854890814398928488662720988971919142701194916532069062507605260229525595691460481531469008254777725698178 (-211266961585068651/50000000000000000:ℚ) true)
private def leaf_adv330B2Span2p86_0_8 : ReplayLeaf 59 11 := (decodeReplayLeaf 16 3640749295240640279422997379088322237505553545600269612650266431846556377685214973422627434057974799198186656101522320259466027287228289651733829370776943941852343839357449728035157367208881170511559321344777847135262475379789088117087352524603520 (-20966477835185049/5000000000000000:ℚ) true)
private def leaf_adv330B2Span2p86_0_9 : ReplayLeaf 59 11 := (decodeReplayLeaf 16 3678819985035059917089639868447925405813180213876617662400348124520586453221005061380323567752876001373992773137030675873439214815367496189709979388567593409528892437003871070218695611325571466536814943052964775254090664948757249206048012383985798 (-52964300895333141/12500000000000000:ℚ) true)
private def leaf_adv330B2Span2p86_0_10 : ReplayLeaf 59 11 := (decodeReplayLeaf 16 3812991218854193573138365949832944761865510096613167500692979203491319006958994358163845712157439723583531914589142971044925140740924123797363670029936812655732294919531353035587705416357455867484635787957254386207713015608805210392197934964146310 (-43916781641124309/10000000000000000:ℚ) true)

private def tree_adv330B2Span2p86_0 : ChartTree 59 11 :=
  .split 2 false
    (.split 2 true
      (.split 0 false
        (.split 1 true
          (.split 1 false
            (.split 0 true
              (.split 2 false
                (.split 2 true
                  (.split 1 true
                    (.split 1 false
                      (.leaf leaf_adv330B2Span2p86_0_0)
                      (.leaf leaf_adv330B2Span2p86_0_1))
                    (.leaf leaf_adv330B2Span2p86_0_2))
                  (.leaf leaf_adv330B2Span2p86_0_3))
                (.leaf leaf_adv330B2Span2p86_0_4))
              (.leaf leaf_adv330B2Span2p86_0_5))
            (.leaf leaf_adv330B2Span2p86_0_6))
          (.leaf leaf_adv330B2Span2p86_0_7))
        (.leaf leaf_adv330B2Span2p86_0_8))
      (.leaf leaf_adv330B2Span2p86_0_9))
    (.leaf leaf_adv330B2Span2p86_0_10)

private theorem support_adv330B2Span2p86_0 : ∀ j, ((model_adv330B2Span2p86_0.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_adv330B2Span2p86_0_0_valid : leaf_adv330B2Span2p86_0_0.Valid model_adv330B2Span2p86_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p86_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false) leaf_adv330B2Span2p86_0_0 (by decide +kernel)
private theorem leaf_adv330B2Span2p86_0_1_valid : leaf_adv330B2Span2p86_0_1.Valid model_adv330B2Span2p86_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p86_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 1 false true) leaf_adv330B2Span2p86_0_1 (by decide +kernel)
private theorem leaf_adv330B2Span2p86_0_2_valid : leaf_adv330B2Span2p86_0_2.Valid model_adv330B2Span2p86_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p86_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true true) leaf_adv330B2Span2p86_0_2 (by decide +kernel)
private theorem leaf_adv330B2Span2p86_0_3_valid : leaf_adv330B2Span2p86_0_3.Valid model_adv330B2Span2p86_0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p86_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true true) leaf_adv330B2Span2p86_0_3 (by decide +kernel)
private theorem leaf_adv330B2Span2p86_0_4_valid : leaf_adv330B2Span2p86_0_4.Valid model_adv330B2Span2p86_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p86_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true) leaf_adv330B2Span2p86_0_4 (by decide +kernel)
private theorem leaf_adv330B2Span2p86_0_5_valid : leaf_adv330B2Span2p86_0_5.Valid model_adv330B2Span2p86_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p86_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true true) leaf_adv330B2Span2p86_0_5 (by decide +kernel)
private theorem leaf_adv330B2Span2p86_0_6_valid : leaf_adv330B2Span2p86_0_6.Valid model_adv330B2Span2p86_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p86_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true) leaf_adv330B2Span2p86_0_6 (by decide +kernel)
private theorem leaf_adv330B2Span2p86_0_7_valid : leaf_adv330B2Span2p86_0_7.Valid model_adv330B2Span2p86_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p86_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 true true) leaf_adv330B2Span2p86_0_7 (by decide +kernel)
private theorem leaf_adv330B2Span2p86_0_8_valid : leaf_adv330B2Span2p86_0_8.Valid model_adv330B2Span2p86_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p86_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 0 false true) leaf_adv330B2Span2p86_0_8 (by decide +kernel)
private theorem leaf_adv330B2Span2p86_0_9_valid : leaf_adv330B2Span2p86_0_9.Valid model_adv330B2Span2p86_0 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p86_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true true) leaf_adv330B2Span2p86_0_9 (by decide +kernel)
private theorem leaf_adv330B2Span2p86_0_10_valid : leaf_adv330B2Span2p86_0_10.Valid model_adv330B2Span2p86_0 ((tailRatioRanges (1:ℚ)).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p86_0) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false true) leaf_adv330B2Span2p86_0_10 (by decide +kernel)

private theorem valid_adv330B2Span2p86_0 : tree_adv330B2Span2p86_0.Valid model_adv330B2Span2p86_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv330B2Span2p86_0_0_valid,leaf_adv330B2Span2p86_0_1_valid⟩,leaf_adv330B2Span2p86_0_2_valid⟩,leaf_adv330B2Span2p86_0_3_valid⟩,leaf_adv330B2Span2p86_0_4_valid⟩,leaf_adv330B2Span2p86_0_5_valid⟩,leaf_adv330B2Span2p86_0_6_valid⟩,leaf_adv330B2Span2p86_0_7_valid⟩,leaf_adv330B2Span2p86_0_8_valid⟩,leaf_adv330B2Span2p86_0_9_valid⟩,leaf_adv330B2Span2p86_0_10_valid⟩

theorem middlePrimal_replay_adv330B2Span2p86_0 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B2Span2p86_0.orders model_adv330B2Span2p86_0.signs := by
    simpa only [model_adv330B2Span2p86_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B2Span2p86_0.orders model_adv330B2Span2p86_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B2Span2p86_0.orders model_adv330B2Span2p86_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B2Span2p86_0.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B2Span2p86_0_0_valid
    · exact cap_adv330B2Span2p86_0_1_valid
    · exact cap_adv330B2Span2p86_0_2_valid
    · exact cap_adv330B2Span2p86_0_3_valid
    · exact cap_adv330B2Span2p86_0_4_valid
    · exact cap_adv330B2Span2p86_0_5_valid
    · exact cap_adv330B2Span2p86_0_6_valid
    · exact cap_adv330B2Span2p86_0_7_valid
    · exact cap_adv330B2Span2p86_0_8_valid
    · exact cap_adv330B2Span2p86_0_9_valid
    · exact cap_adv330B2Span2p86_0_10_valid
  have hExtra : model_adv330B2Span2p86_0.extra.eval (chartPoint p X)≤model_adv330B2Span2p86_0.extra.bound := by
    simp only [model_adv330B2Span2p86_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B2Span2p86_0.signs i (model_adv330B2Span2p86_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B2Span2p86_0 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_adv330B2Span2p86_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B2Span2p86_0 valid_adv330B2Span2p86_0
private def cap_adv330B2Span2p86_1_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_adv330B2Span2p86_1_4_valid : cap_adv330B2Span2p86_1_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span2p86_1_4) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B2Span2p86_1 : ChartReplay 128 27 6 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 557895267429808002211328029342117864361321377375018190871284808791139271394348380718831862437622731080429287823689726827384535181624280127638355163349392154052678072062822257843901079838919103615649797850135744720324909842485716092289252098760600434844666142413492466693453767621270506046435229350760919563700984016062630037692769088324911132183785897380620154463769211430416051356926637614489269282024478471127667541794290624307796826263891509200083488687685528552802851228161391327186676247394189916021666693715261269808505626653867798918016312230248443181268752054874696178653014736108716972676381447700036571691999362167687403364716917522917682749051310662352744609820761722972196952584335622791 j.val
  caps := ![cap_adv330B2Span2p86_0_0,cap_adv330B2Span2p86_0_6,cap_adv330B2Span2p86_0_10,cap_adv330B2Span2p86_0_8,cap_adv330B2Span2p86_1_4,cap_adv330B2Span2p86_0_9]
  extra := asRow 0 0

private def leaf_adv330B2Span2p86_1_0 : ReplayLeaf 27 6 := (decodeReplayLeaf 16 3833557641448224616613491423525619812609520997284430766969901464883086512768603228918395447034439007902963499056019227252607797377147353660098401719700548815812471193417142592038247552200314449164307391180190325237033685203530412267904857910841474 (-44153658795191769/10000000000000000:ℚ) true)
private def leaf_adv330B2Span2p86_1_1 : ReplayLeaf 27 6 := (decodeReplayLeaf 16 3418569673849720849095881564662019910651326100382011589490029280802698522091968715002889906096599451715775548671008602514465668224163424457184273825379528702278139975692656992337123253568483438012051800066244043627681751644813068748181784815661186 (-984349095249267155727/250000000000000000000:ℚ) true)
private def leaf_adv330B2Span2p86_1_2 : ReplayLeaf 27 6 := (decodeReplayLeaf 16 3520629912055409488969673610930074550047892136915932152076468673557368741402489069161474575880396632225281705494221792738250444590069975501174708285413063140758928901243471147645004521573007181369958426638357429641174694266998670393362426443841664 (-202747299077530353/50000000000000000:ℚ) true)
private def leaf_adv330B2Span2p86_1_3 : ReplayLeaf 27 6 := (decodeReplayLeaf 16 3690276493379483645994163753533995367647980477643272657168074353000406633521296863664839864323775048114983098516956350660640633570919184142695542498966623431780070543509678156846384230314257841841863576943455661427292409328283463981924272030314628 (-1062584832957485937657/250000000000000000000:ℚ) true)
private def leaf_adv330B2Span2p86_1_4 : ReplayLeaf 27 6 := (decodeReplayLeaf 16 3729146303028592987848941487470051951071716752236004857450128786277276435107529294780883072713921159686415898734438627139892976314543346661843846829955837913014406309650401082422590655373554146986557234682790156757040436000077700690980053623914630 (-21475541727236721/5000000000000000:ℚ) true)
private def leaf_adv330B2Span2p86_1_5 : ReplayLeaf 27 6 := (decodeReplayLeaf 16 3530098466503167146231073668416070939384713455320578776468747824330138539271497947391864260325065326609656740529395898299063771155837601895621948469349415051894078637310334047366368305743617585273539851150756706308445135588887587888892974713868422 (-101646287631306657/25000000000000000:ℚ) true)
private def leaf_adv330B2Span2p86_1_6 : ReplayLeaf 27 6 := (decodeReplayLeaf 16 3671230612498530830902812713279082576905075967018126113077152286449153216018882864674721256101079077798954533588856203662103957706285151518775614095035205536373598851121239123825444737205875746859705214667187211184516421529488965810823336244588672 (-211420151537866800261/50000000000000000000:ℚ) true)

private def tree_adv330B2Span2p86_1 : ChartTree 27 6 :=
  .split 2 true
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.split 0 false
            (.split 0 true
              (.leaf leaf_adv330B2Span2p86_1_0)
              (.leaf leaf_adv330B2Span2p86_1_1))
            (.leaf leaf_adv330B2Span2p86_1_2))
          (.leaf leaf_adv330B2Span2p86_1_3))
        (.leaf leaf_adv330B2Span2p86_1_4))
      (.leaf leaf_adv330B2Span2p86_1_5))
    (.leaf leaf_adv330B2Span2p86_1_6)

private theorem support_adv330B2Span2p86_1 : ∀ j, ((model_adv330B2Span2p86_1.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_adv330B2Span2p86_1_0_valid : leaf_adv330B2Span2p86_1_0.Valid model_adv330B2Span2p86_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p86_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false) leaf_adv330B2Span2p86_1_0 (by decide +kernel)
private theorem leaf_adv330B2Span2p86_1_1_valid : leaf_adv330B2Span2p86_1_1.Valid model_adv330B2Span2p86_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p86_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true true) leaf_adv330B2Span2p86_1_1 (by decide +kernel)
private theorem leaf_adv330B2Span2p86_1_2_valid : leaf_adv330B2Span2p86_1_2.Valid model_adv330B2Span2p86_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p86_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_adv330B2Span2p86_1_2 (by decide +kernel)
private theorem leaf_adv330B2Span2p86_1_3_valid : leaf_adv330B2Span2p86_1_3.Valid model_adv330B2Span2p86_1 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p86_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv330B2Span2p86_1_3 (by decide +kernel)
private theorem leaf_adv330B2Span2p86_1_4_valid : leaf_adv330B2Span2p86_1_4.Valid model_adv330B2Span2p86_1 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p86_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv330B2Span2p86_1_4 (by decide +kernel)
private theorem leaf_adv330B2Span2p86_1_5_valid : leaf_adv330B2Span2p86_1_5.Valid model_adv330B2Span2p86_1 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p86_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) leaf_adv330B2Span2p86_1_5 (by decide +kernel)
private theorem leaf_adv330B2Span2p86_1_6_valid : leaf_adv330B2Span2p86_1_6.Valid model_adv330B2Span2p86_1 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p86_1) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv330B2Span2p86_1_6 (by decide +kernel)

private theorem valid_adv330B2Span2p86_1 : tree_adv330B2Span2p86_1.Valid model_adv330B2Span2p86_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv330B2Span2p86_1_0_valid,leaf_adv330B2Span2p86_1_1_valid⟩,leaf_adv330B2Span2p86_1_2_valid⟩,leaf_adv330B2Span2p86_1_3_valid⟩,leaf_adv330B2Span2p86_1_4_valid⟩,leaf_adv330B2Span2p86_1_5_valid⟩,leaf_adv330B2Span2p86_1_6_valid⟩

theorem middlePrimal_replay_adv330B2Span2p86_1 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B2Span2p86_1.orders model_adv330B2Span2p86_1.signs := by
    simpa only [model_adv330B2Span2p86_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B2Span2p86_1.orders model_adv330B2Span2p86_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B2Span2p86_1.orders model_adv330B2Span2p86_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B2Span2p86_1.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B2Span2p86_0_0_valid
    · exact cap_adv330B2Span2p86_0_6_valid
    · exact cap_adv330B2Span2p86_0_10_valid
    · exact cap_adv330B2Span2p86_0_8_valid
    · exact cap_adv330B2Span2p86_1_4_valid
    · exact cap_adv330B2Span2p86_0_9_valid
  have hExtra : model_adv330B2Span2p86_1.extra.eval (chartPoint p X)≤model_adv330B2Span2p86_1.extra.bound := by
    simp only [model_adv330B2Span2p86_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B2Span2p86_1.signs i (model_adv330B2Span2p86_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B2Span2p86_1 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_adv330B2Span2p86_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B2Span2p86_1 valid_adv330B2Span2p86_1
private def cap_adv330B2Span2p86_2_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_adv330B2Span2p86_2_3_valid : cap_adv330B2Span2p86_2_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span2p86_2_3) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B2Span2p86_2 : ChartReplay 128 34 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 3593377286610198478061011205834781398084519052639463458261585018897789653729477210745113007320273559349141688297958967937666933754649807507667793446597227348484937894619562948876481131668376593805859024650517140752593962311961751125960073071397849374042159754244150629683827162614823847270311803662168695957691627795812034433084099049999467049145238743580624454614941379321297935096884294459400918925670190454990981126628292787266336273228584858778196793711056718064425475147262360871306515310235723393482308083426858977817881867822602150039285795408953583161748241190552150313494053517597627632944436870521067362023707397929746557546888437360843235153335768163384608583378191806819538493769266740831127900820097000441368646406828669619125443934171835198832126395265884992560878680402984284154531179630354116596457470823870792104034800918264450262142547332885536056405131322256766 j.val
  caps := ![cap_adv330B2Span2p86_0_0,cap_adv330B2Span2p86_0_8,cap_adv330B2Span2p86_0_9,cap_adv330B2Span2p86_2_3,cap_adv330B2Span2p86_0_6,cap_adv330B2Span2p86_0_7,cap_adv330B2Span2p86_1_4,cap_adv330B2Span2p86_0_10]
  extra := asRow 0 0

private def leaf_adv330B2Span2p86_2_0 : ReplayLeaf 34 8 := (decodeReplayLeaf 16 3833585746087182327069436561664559325986737746176573899465042523845076841963284060920076593560125676022558787421195718340493704838280965428618547312321914443133588398733029872662782169653254677810268563744288886543497713123501914393131721427865728 (-220769909463357699/50000000000000000:ℚ) true)
private def leaf_adv330B2Span2p86_2_1 : ReplayLeaf 34 8 := (decodeReplayLeaf 16 3555378367846371609846099981182070344794047869759488510719167151103325386593481863746481925049462567743512526061618995114892194219623771945222201026548296557923529075497583632297983046453986670544772628760784175580537729434279330837153395551051904 (-204748407928632081/50000000000000000:ℚ) true)
private def leaf_adv330B2Span2p86_2_2 : ReplayLeaf 34 8 := (decodeReplayLeaf 16 3259339703181717385680837240217559322294816465167442140867284841828094466064357462395912196297636484165185397926610541246382096680278890214160012544182035916873718301521566573149957117315961356886314774105006369011401961330882800015381952276406402 (-187700025113512857/50000000000000000:ℚ) true)
private def leaf_adv330B2Span2p86_2_3 : ReplayLeaf 34 8 := (decodeReplayLeaf 16 3552280997001504934763025920053975645148489425263088879175634364044992452671646601914541864126791796340639102385305814174021569941088353427502520806411435909298960210701629519885028280980963517068042528024837141243294383627687093627710948218142850 (-2557125403355053581/625000000000000000:ℚ) true)
private def leaf_adv330B2Span2p86_2_4 : ReplayLeaf 34 8 := (decodeReplayLeaf 16 3720243852587414722025811841514414322359960958298238111377782241622192041729190639095055544245204474132716883831205750192812431112368506516826205556903342094419329095245340603225548328727889367214288065763201288321696802990151591613462503637426304 (-214242738625960029/50000000000000000:ℚ) true)
private def leaf_adv330B2Span2p86_2_5 : ReplayLeaf 34 8 := (decodeReplayLeaf 16 3716583763837047381160688494773585155596546395158532464575534965241175270300642733099957429414778968569127359137497762532514994437676427460891229631232660901089226027086219165891564624437674227383738711440036255963293451783783291606152891082342530 (-42806391451644891/10000000000000000:ℚ) true)
private def leaf_adv330B2Span2p86_2_6 : ReplayLeaf 34 8 := (decodeReplayLeaf 16 3758353716966627426099374268048724657485340407736549670142222504681257368052746126217692727661505020422235183463552726207058628147011658511434466893282135394551956364057984185949330002087906895284953038185221370359577627312217766011313384668299523 (-270546784374116558319/62500000000000000000:ℚ) true)

private def tree_adv330B2Span2p86_2 : ChartTree 34 8 :=
  .split 1 true
    (.split 2 false
      (.split 1 false
        (.split 2 true
          (.split 0 true
            (.split 0 false
              (.leaf leaf_adv330B2Span2p86_2_0)
              (.leaf leaf_adv330B2Span2p86_2_1))
            (.leaf leaf_adv330B2Span2p86_2_2))
          (.leaf leaf_adv330B2Span2p86_2_3))
        (.leaf leaf_adv330B2Span2p86_2_4))
      (.leaf leaf_adv330B2Span2p86_2_5))
    (.leaf leaf_adv330B2Span2p86_2_6)

private theorem support_adv330B2Span2p86_2 : ∀ j, ((model_adv330B2Span2p86_2.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_adv330B2Span2p86_2_0_valid : leaf_adv330B2Span2p86_2_0.Valid model_adv330B2Span2p86_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p86_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false) leaf_adv330B2Span2p86_2_0 (by decide +kernel)
private theorem leaf_adv330B2Span2p86_2_1_valid : leaf_adv330B2Span2p86_2_1.Valid model_adv330B2Span2p86_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p86_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false true) leaf_adv330B2Span2p86_2_1 (by decide +kernel)
private theorem leaf_adv330B2Span2p86_2_2_valid : leaf_adv330B2Span2p86_2_2.Valid model_adv330B2Span2p86_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p86_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true) leaf_adv330B2Span2p86_2_2 (by decide +kernel)
private theorem leaf_adv330B2Span2p86_2_3_valid : leaf_adv330B2Span2p86_2_3.Valid model_adv330B2Span2p86_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p86_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_adv330B2Span2p86_2_3 (by decide +kernel)
private theorem leaf_adv330B2Span2p86_2_4_valid : leaf_adv330B2Span2p86_2_4.Valid model_adv330B2Span2p86_2 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p86_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv330B2Span2p86_2_4 (by decide +kernel)
private theorem leaf_adv330B2Span2p86_2_5_valid : leaf_adv330B2Span2p86_2_5.Valid model_adv330B2Span2p86_2 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p86_2) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true) leaf_adv330B2Span2p86_2_5 (by decide +kernel)
private theorem leaf_adv330B2Span2p86_2_6_valid : leaf_adv330B2Span2p86_2_6.Valid model_adv330B2Span2p86_2 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p86_2) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv330B2Span2p86_2_6 (by decide +kernel)

private theorem valid_adv330B2Span2p86_2 : tree_adv330B2Span2p86_2.Valid model_adv330B2Span2p86_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv330B2Span2p86_2_0_valid,leaf_adv330B2Span2p86_2_1_valid⟩,leaf_adv330B2Span2p86_2_2_valid⟩,leaf_adv330B2Span2p86_2_3_valid⟩,leaf_adv330B2Span2p86_2_4_valid⟩,leaf_adv330B2Span2p86_2_5_valid⟩,leaf_adv330B2Span2p86_2_6_valid⟩

theorem middlePrimal_replay_adv330B2Span2p86_2 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B2Span2p86_2.orders model_adv330B2Span2p86_2.signs := by
    simpa only [model_adv330B2Span2p86_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B2Span2p86_2.orders model_adv330B2Span2p86_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B2Span2p86_2.orders model_adv330B2Span2p86_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B2Span2p86_2.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B2Span2p86_0_0_valid
    · exact cap_adv330B2Span2p86_0_8_valid
    · exact cap_adv330B2Span2p86_0_9_valid
    · exact cap_adv330B2Span2p86_2_3_valid
    · exact cap_adv330B2Span2p86_0_6_valid
    · exact cap_adv330B2Span2p86_0_7_valid
    · exact cap_adv330B2Span2p86_1_4_valid
    · exact cap_adv330B2Span2p86_0_10_valid
  have hExtra : model_adv330B2Span2p86_2.extra.eval (chartPoint p X)≤model_adv330B2Span2p86_2.extra.bound := by
    simp only [model_adv330B2Span2p86_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B2Span2p86_2.signs i (model_adv330B2Span2p86_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B2Span2p86_2 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_adv330B2Span2p86_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B2Span2p86_2 valid_adv330B2Span2p86_2
private def model_adv330B2Span2p86_3 : ChartReplay 128 31 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 7850208206108650649441558221438380372425998051122019718232047407081757618048393465185484523478560708630629998013694721476416582341566771981641284955196726347710401417713654826510605407595028837821295444867550847597825095225164891262295170629231480787854393523869413364186141418711296505028732558259971529334682275955624061552123487011080196736253908681687689771507022119524998518131172098892690165440312600138362001138040126230040561038376006087346168855073375876071956327794412423215290401719398652314762745157349711984521081190016673801374689573512332363240050379107383083234544607882049585285616114222860411253562182851754560069743156494880079464288677093988696692951456885392733031013585115483314201711453001326105526709496643027962123858709594807510576190275133657156978590122115579664402363512412 j.val
  caps := ![cap_adv330B2Span2p86_0_0,cap_adv330B2Span2p86_0_8,cap_adv330B2Span2p86_1_4,cap_adv330B2Span2p86_0_9,cap_adv330B2Span2p86_2_3]
  extra := asRow 0 0

private def leaf_adv330B2Span2p86_3_0 : ReplayLeaf 31 5 := (decodeReplayLeaf 16 3833420842964625374328928030513531120482530224496278532162609703643583044160271198320280255170663496547507691045778828390427190750445964791851007790495633580458528338957422716535184764994256737615649351227444549841748188783270454822702546424672384 (-275950515020335481991/62500000000000000000:ℚ) true)
private def leaf_adv330B2Span2p86_3_1 : ReplayLeaf 31 5 := (decodeReplayLeaf 16 3494344547067134080730937089814181015961007380568154720811648988511173343001122300995938850302661251076736034850857592878336983544264307066807003840769357123357526634605201550488703482052116106809090905514586392192924228119901941307477485481029760 (-503083915367471274201/125000000000000000000:ℚ) true)
private def leaf_adv330B2Span2p86_3_2 : ReplayLeaf 31 5 := (decodeReplayLeaf 16 3524307921094563979526221879072450545805810191620869188060271447455468671170562843897230902626189367114386162245578505421162414511322258413766133099456802458985080054067243607212953235112724325196502521306573477701127968751534382764586064445583490 (-202959113254792281/50000000000000000:ℚ) true)
private def leaf_adv330B2Span2p86_3_3 : ReplayLeaf 31 5 := (decodeReplayLeaf 16 3231623554205892940642259205596727364866128385974410109014169276588747187563048911218641114377799898729538445010228746505406747616253609934738832819036261326644869677120756371873241372277166113667435638139199204800054852551507787160185755232919682 (-186103896891363663/50000000000000000:ℚ) true)
private def leaf_adv330B2Span2p86_3_4 : ReplayLeaf 31 5 := (decodeReplayLeaf 16 3189696251563856386021483574930198986870037223729382795463221762424027492199282624692819532223367608582776392864944271597275773055935387910553586205341124104323020744475433919010802868502548206791883825672282082642892513691608491557347811776024836 (-36737875687274091/10000000000000000:ℚ) true)
private def leaf_adv330B2Span2p86_3_5 : ReplayLeaf 31 5 := (decodeReplayLeaf 16 3708260857619038843991893244971009225044811887062119085830978006779349271301259691324710976549208591039750470171217064593905333458699233719634833780416600252690169374846527816429863318851686357031335864359041272182209920653513799918851136892875012 (-2135526561694648600839/500000000000000000000:ℚ) true)
private def leaf_adv330B2Span2p86_3_6 : ReplayLeaf 31 5 := (decodeReplayLeaf 16 3661566680018502941714904138142794904988175071257859851273546797788936540523667986957985568426226621373162039050382323941725340689990091776526743986227241033129646649961159343157216293918542780642854180146082656245279784798359471132401968206114946 (-4217272283345661/1000000000000000:ℚ) true)

private def tree_adv330B2Span2p86_3 : ChartTree 31 5 :=
  .split 1 true
    (.split 1 false
      (.split 2 true
        (.split 0 true
          (.split 2 false
            (.split 0 false
              (.leaf leaf_adv330B2Span2p86_3_0)
              (.leaf leaf_adv330B2Span2p86_3_1))
            (.leaf leaf_adv330B2Span2p86_3_2))
          (.leaf leaf_adv330B2Span2p86_3_3))
        (.leaf leaf_adv330B2Span2p86_3_4))
      (.leaf leaf_adv330B2Span2p86_3_5))
    (.leaf leaf_adv330B2Span2p86_3_6)

private theorem support_adv330B2Span2p86_3 : ∀ j, ((model_adv330B2Span2p86_3.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_adv330B2Span2p86_3_0_valid : leaf_adv330B2Span2p86_3_0.Valid model_adv330B2Span2p86_3 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p86_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false) leaf_adv330B2Span2p86_3_0 (by decide +kernel)
private theorem leaf_adv330B2Span2p86_3_1_valid : leaf_adv330B2Span2p86_3_1.Valid model_adv330B2Span2p86_3 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p86_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false true) leaf_adv330B2Span2p86_3_1 (by decide +kernel)
private theorem leaf_adv330B2Span2p86_3_2_valid : leaf_adv330B2Span2p86_3_2.Valid model_adv330B2Span2p86_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p86_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 2 false true) leaf_adv330B2Span2p86_3_2 (by decide +kernel)
private theorem leaf_adv330B2Span2p86_3_3_valid : leaf_adv330B2Span2p86_3_3.Valid model_adv330B2Span2p86_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p86_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true true) leaf_adv330B2Span2p86_3_3 (by decide +kernel)
private theorem leaf_adv330B2Span2p86_3_4_valid : leaf_adv330B2Span2p86_3_4.Valid model_adv330B2Span2p86_3 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p86_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true true) leaf_adv330B2Span2p86_3_4 (by decide +kernel)
private theorem leaf_adv330B2Span2p86_3_5_valid : leaf_adv330B2Span2p86_3_5.Valid model_adv330B2Span2p86_3 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p86_3) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv330B2Span2p86_3_5 (by decide +kernel)
private theorem leaf_adv330B2Span2p86_3_6_valid : leaf_adv330B2Span2p86_3_6.Valid model_adv330B2Span2p86_3 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p86_3) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv330B2Span2p86_3_6 (by decide +kernel)

private theorem valid_adv330B2Span2p86_3 : tree_adv330B2Span2p86_3.Valid model_adv330B2Span2p86_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv330B2Span2p86_3_0_valid,leaf_adv330B2Span2p86_3_1_valid⟩,leaf_adv330B2Span2p86_3_2_valid⟩,leaf_adv330B2Span2p86_3_3_valid⟩,leaf_adv330B2Span2p86_3_4_valid⟩,leaf_adv330B2Span2p86_3_5_valid⟩,leaf_adv330B2Span2p86_3_6_valid⟩

theorem middlePrimal_replay_adv330B2Span2p86_3 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B2Span2p86_3.orders model_adv330B2Span2p86_3.signs := by
    simpa only [model_adv330B2Span2p86_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B2Span2p86_3.orders model_adv330B2Span2p86_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B2Span2p86_3.orders model_adv330B2Span2p86_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B2Span2p86_3.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B2Span2p86_0_0_valid
    · exact cap_adv330B2Span2p86_0_8_valid
    · exact cap_adv330B2Span2p86_1_4_valid
    · exact cap_adv330B2Span2p86_0_9_valid
    · exact cap_adv330B2Span2p86_2_3_valid
  have hExtra : model_adv330B2Span2p86_3.extra.eval (chartPoint p X)≤model_adv330B2Span2p86_3.extra.bound := by
    simp only [model_adv330B2Span2p86_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B2Span2p86_3.signs i (model_adv330B2Span2p86_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B2Span2p86_3 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_adv330B2Span2p86_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B2Span2p86_3 valid_adv330B2Span2p86_3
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
    let O : Fin 4 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]]]
    let S : Fin 4 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,false,true]],![![true,true,true],![true,false,false],![false,false,true]],![![true,true,true],![true,false,false],![true,true,false]],![![true,true,true],![true,false,false],![false,true,false]]]
    OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B2Span2p86_0 p ha hb X h
  · exact middlePrimal_replay_adv330B2Span2p86_1 p ha hb X h
  · exact middlePrimal_replay_adv330B2Span2p86_2 p ha hb X h
  · exact middlePrimal_replay_adv330B2Span2p86_3 p ha hb X h

#print axioms solution
