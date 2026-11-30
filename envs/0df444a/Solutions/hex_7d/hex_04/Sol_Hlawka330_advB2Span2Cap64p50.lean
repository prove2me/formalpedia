-- Prove2me | solution 1 for Hlawka330.advB2Span2Cap64p50
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:51:45.720946+00:00
-- url     : https://prove2.me/submissions/63824e06-875f-4951-a382-2569f3b92ef7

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
private def cap_Hlawka330_advB2Span2Cap64p50_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p50_0_0_valid : cap_Hlawka330_advB2Span2Cap64p50_0_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p50_0_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p50_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5395607/100000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p50_0_1_valid : cap_Hlawka330_advB2Span2Cap64p50_0_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p50_0_1) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p50_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(19915681/50000000:ℚ),(863841/4000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p50_0_2_valid : cap_Hlawka330_advB2Span2Cap64p50_0_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p50_0_2) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p50_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(19915681/50000000:ℚ),(1268841/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p50_0_3_valid : cap_Hlawka330_advB2Span2Cap64p50_0_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p50_0_3) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p50_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3355939925491/5000000000000:ℚ),(38116687/100000000:ℚ),(38116687/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p50_0_4_valid : cap_Hlawka330_advB2Span2Cap64p50_0_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p50_0_4) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p50_0 : ChartReplay 128 18 5 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 3641538144857007465345687381283395506118206169915379897662288707740942117153144510304105045078511412338052163192086492555150305430841817263356554417967199165648014872915083882530918167952761138070113370112444003351131696774267149368294026699408155563504385820393716228299282014760923213232409635909703245086076619824385323608595024334892362183408622282468511645344889717145134515905961850474434279830443131175848644763840079494803841137910241602100832339327820592690 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p50_0_0,cap_Hlawka330_advB2Span2Cap64p50_0_1,cap_Hlawka330_advB2Span2Cap64p50_0_2,cap_Hlawka330_advB2Span2Cap64p50_0_3,cap_Hlawka330_advB2Span2Cap64p50_0_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p50_0_0 : ReplayLeaf 18 5 := (decodeReplayLeaf 16 3568062442019730081328428994511085576475049760399792744285775971804768995424761590517017835073987410017121083559241609013033644576988201135146907629219767401959498931139680129425331327001032751822776322476780347989594493729633905397674669590339714 (-136644043136681139/31250000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p50_0_1 : ReplayLeaf 18 5 := (decodeReplayLeaf 16 3244307003252896973145211843057149238347803566531601925494107784516738818919665352239520842196233246319892009349995737549970987764981786524982897819957847399595425153708494756826753471188289980805350541023022114373084729296522525401741089030205569 (-26035732579160590479/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p50_0_2 : ReplayLeaf 18 5 := (decodeReplayLeaf 16 2438884416295223648114696721298537214819860801388767764756337885268894247696693832763688029028970754122476480720387195785200251437695351978367110997439801153254028472624374788568399130910232112970044235435941906745558118252373060565891143802781826 (-2190979106971665965379/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p50_0_3 : ReplayLeaf 18 5 := (decodeReplayLeaf 16 1583496704141441493039971987782132691904959282899108101965406038743586917247344652216011586819534940974323811058966944950179570512357362271789857505611976498064985296746372431623564187775922397458026926542803471862390726628610024448101075164790913 (-266213431684940601123/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p50_0_4 : ReplayLeaf 18 5 := (decodeReplayLeaf 16 1235853598560513391912026622567775430360923206632512071968509067216629526910566052004407070743909019683751764808775503428204272665028226130120029653674333593245645221439485519760349149141636726891687574064868244304867929039653400901334555901403266 (-5473718529653159163/1250000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p50_0 : ChartTree 18 5 :=
  .split 2 false
    (.leaf leaf_Hlawka330_advB2Span2Cap64p50_0_0)
    (.split 1 false
      (.leaf leaf_Hlawka330_advB2Span2Cap64p50_0_1)
      (.split 2 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p50_0_2)
        (.split 1 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p50_0_3)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p50_0_4))))

private theorem support_Hlawka330_advB2Span2Cap64p50_0 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p50_0.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p50_0_0_valid : leaf_Hlawka330_advB2Span2Cap64p50_0_0.Valid model_Hlawka330_advB2Span2Cap64p50_0 ((tailRatioRanges (1:ℚ)).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p50_0) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p50_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p50_0_1_valid : leaf_Hlawka330_advB2Span2Cap64p50_0_1.Valid model_Hlawka330_advB2Span2Cap64p50_0 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p50_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p50_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p50_0_2_valid : leaf_Hlawka330_advB2Span2Cap64p50_0_2.Valid model_Hlawka330_advB2Span2Cap64p50_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p50_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p50_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p50_0_3_valid : leaf_Hlawka330_advB2Span2Cap64p50_0_3.Valid model_Hlawka330_advB2Span2Cap64p50_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p50_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p50_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p50_0_4_valid : leaf_Hlawka330_advB2Span2Cap64p50_0_4.Valid model_Hlawka330_advB2Span2Cap64p50_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p50_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p50_0_4 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p50_0 : tree_Hlawka330_advB2Span2Cap64p50_0.Valid model_Hlawka330_advB2Span2Cap64p50_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_Hlawka330_advB2Span2Cap64p50_0_0_valid,⟨leaf_Hlawka330_advB2Span2Cap64p50_0_1_valid,⟨leaf_Hlawka330_advB2Span2Cap64p50_0_2_valid,⟨leaf_Hlawka330_advB2Span2Cap64p50_0_3_valid,leaf_Hlawka330_advB2Span2Cap64p50_0_4_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p50_0 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p50_0.orders model_Hlawka330_advB2Span2Cap64p50_0.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p50_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p50_0.orders model_Hlawka330_advB2Span2Cap64p50_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p50_0.orders model_Hlawka330_advB2Span2Cap64p50_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p50_0.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p50_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p50_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p50_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p50_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p50_0_4_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p50_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p50_0.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p50_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p50_0.signs i (model_Hlawka330_advB2Span2Cap64p50_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p50_0 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p50_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p50_0 valid_Hlawka330_advB2Span2Cap64p50_0

private def model_Hlawka330_advB2Span2Cap64p50_1 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 3517520727275816221064706842091839194331713589649812 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p50_1_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 3430076817428743733582138080690678354594042879463125917649868607422469079820299105190308602850817431035671936003462045490361267450105444430611786944471094774727656092506426956910290856703823879238620145265254989592053966582955358989865317248798754 (-1072531897931819336103/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p50_1 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p50_1_0

private theorem support_Hlawka330_advB2Span2Cap64p50_1 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p50_1.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p50_1_0_valid : leaf_Hlawka330_advB2Span2Cap64p50_1_0.Valid model_Hlawka330_advB2Span2Cap64p50_1 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p50_1) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p50_1_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p50_1 : tree_Hlawka330_advB2Span2Cap64p50_1.Valid model_Hlawka330_advB2Span2Cap64p50_1 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p50_1_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p50_1 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p50_1.orders model_Hlawka330_advB2Span2Cap64p50_1.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p50_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p50_1.orders model_Hlawka330_advB2Span2Cap64p50_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p50_1.orders model_Hlawka330_advB2Span2Cap64p50_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p50_1.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p50_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p50_1.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p50_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p50_1.signs i (model_Hlawka330_advB2Span2Cap64p50_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p50_1 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p50_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p50_1 valid_Hlawka330_advB2Span2Cap64p50_1

private def model_Hlawka330_advB2Span2Cap64p50_2 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 2196250693023391989346889071260676574158355023914220 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p50_2_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 794463629641498677117379965987308784809879441964919185421650436419423248807030287733803734836527599882594600880952147207262695606443225249319607492990547083119126021878122324562674012235883861726762151572804877131982752608966041634 (-1030240226456184106569/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p50_2 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p50_2_0

private theorem support_Hlawka330_advB2Span2Cap64p50_2 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p50_2.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p50_2_0_valid : leaf_Hlawka330_advB2Span2Cap64p50_2_0.Valid model_Hlawka330_advB2Span2Cap64p50_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p50_2) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p50_2_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p50_2 : tree_Hlawka330_advB2Span2Cap64p50_2.Valid model_Hlawka330_advB2Span2Cap64p50_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p50_2_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p50_2 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p50_2.orders model_Hlawka330_advB2Span2Cap64p50_2.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p50_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p50_2.orders model_Hlawka330_advB2Span2Cap64p50_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p50_2.orders model_Hlawka330_advB2Span2Cap64p50_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p50_2.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p50_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p50_2.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p50_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p50_2.signs i (model_Hlawka330_advB2Span2Cap64p50_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p50_2 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p50_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p50_2 valid_Hlawka330_advB2Span2Cap64p50_2

private def model_Hlawka330_advB2Span2Cap64p50_3 : ChartReplay 128 6 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 55164302196628258274919220501184805857164809051750073437543941649861914760187859133981826784052837792986100606960910359652303188478466839605488143614241508 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p50_3_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 2572272444934738549427070661463795669009708526017431790320934727232147994652411665018389464479258159375496293037258455020435016648744533661846379632274892375646836977819625328174095492335776327111855580709288004592819089976711012603064916796289024 (-1097916058872719450247/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p50_3 : ChartTree 6 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p50_3_0

private theorem support_Hlawka330_advB2Span2Cap64p50_3 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p50_3.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p50_3_0_valid : leaf_Hlawka330_advB2Span2Cap64p50_3_0.Valid model_Hlawka330_advB2Span2Cap64p50_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p50_3) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p50_3_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p50_3 : tree_Hlawka330_advB2Span2Cap64p50_3.Valid model_Hlawka330_advB2Span2Cap64p50_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p50_3_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p50_3 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p50_3.orders model_Hlawka330_advB2Span2Cap64p50_3.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p50_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p50_3.orders model_Hlawka330_advB2Span2Cap64p50_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p50_3.orders model_Hlawka330_advB2Span2Cap64p50_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p50_3.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p50_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p50_3.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p50_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p50_3.signs i (model_Hlawka330_advB2Span2Cap64p50_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p50_3 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p50_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p50_3 valid_Hlawka330_advB2Span2Cap64p50_3

private def model_Hlawka330_advB2Span2Cap64p50_4 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 2269569710408156140320232708358246703402234870246604 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p50_4_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 640608286765154252966989400600724730159726161823070300840720287991305041761179316359064283662564636995173944056486400244304201271155694824706550979247764102636897490850831918953898633055964834488093608657563146477511892070592573440 (-2171718620219944294839/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p50_4 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p50_4_0

private theorem support_Hlawka330_advB2Span2Cap64p50_4 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p50_4.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p50_4_0_valid : leaf_Hlawka330_advB2Span2Cap64p50_4_0.Valid model_Hlawka330_advB2Span2Cap64p50_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p50_4) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p50_4_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p50_4 : tree_Hlawka330_advB2Span2Cap64p50_4.Valid model_Hlawka330_advB2Span2Cap64p50_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p50_4_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p50_4 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p50_4.orders model_Hlawka330_advB2Span2Cap64p50_4.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p50_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p50_4.orders model_Hlawka330_advB2Span2Cap64p50_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p50_4.orders model_Hlawka330_advB2Span2Cap64p50_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p50_4.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p50_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p50_4.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p50_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p50_4.signs i (model_Hlawka330_advB2Span2Cap64p50_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p50_4 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p50_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p50_4 valid_Hlawka330_advB2Span2Cap64p50_4

private def model_Hlawka330_advB2Span2Cap64p50_5 : ChartReplay 128 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 13355825192290428220988189265643561485706543902455976597186714264455851654767546159911393164783979781785 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p50_5_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 3666801071348314054235936949396051050553781714108605703054871227287821139620847708517097864691212703606614874579913060073026741774923309288446322609949707568855994842516481680834117500617579719089489332476720118301417588985726580759869126114218018 (-2111650575747615520893/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p50_5 : ChartTree 4 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p50_5_0

private theorem support_Hlawka330_advB2Span2Cap64p50_5 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p50_5.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p50_5_0_valid : leaf_Hlawka330_advB2Span2Cap64p50_5_0.Valid model_Hlawka330_advB2Span2Cap64p50_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p50_5) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p50_5_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p50_5 : tree_Hlawka330_advB2Span2Cap64p50_5.Valid model_Hlawka330_advB2Span2Cap64p50_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p50_5_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p50_5 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p50_5.orders model_Hlawka330_advB2Span2Cap64p50_5.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p50_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p50_5.orders model_Hlawka330_advB2Span2Cap64p50_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p50_5.orders model_Hlawka330_advB2Span2Cap64p50_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p50_5.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p50_5.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p50_5.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p50_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p50_5.signs i (model_Hlawka330_advB2Span2Cap64p50_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p50_5 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p50_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p50_5 valid_Hlawka330_advB2Span2Cap64p50_5

private def model_Hlawka330_advB2Span2Cap64p50_6 : ChartReplay 128 5 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 1033356922702042767256081918326930995370711340682827595525781724942670444333683442588407776358260024758790967636882019196399707368 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p50_6_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 16 3695317095539839141170670472571070947319384351946238677369606868561806857301413040486773468631309991910576658020007573442268478925059651763335029285508015891956714934730364838919580979172106681217373637799071918183411738606846767583328056886784034 (-266009058060813876621/62500000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p50_6 : ChartTree 5 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p50_6_0

private theorem support_Hlawka330_advB2Span2Cap64p50_6 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p50_6.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p50_6_0_valid : leaf_Hlawka330_advB2Span2Cap64p50_6_0.Valid model_Hlawka330_advB2Span2Cap64p50_6 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p50_6) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p50_6_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p50_6 : tree_Hlawka330_advB2Span2Cap64p50_6.Valid model_Hlawka330_advB2Span2Cap64p50_6 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p50_6_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p50_6 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p50_6.orders model_Hlawka330_advB2Span2Cap64p50_6.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p50_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p50_6.orders model_Hlawka330_advB2Span2Cap64p50_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p50_6.orders model_Hlawka330_advB2Span2Cap64p50_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p50_6.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p50_6.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p50_6.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p50_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p50_6.signs i (model_Hlawka330_advB2Span2Cap64p50_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p50_6 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p50_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p50_6 valid_Hlawka330_advB2Span2Cap64p50_6

private def model_Hlawka330_advB2Span2Cap64p50_7 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 905564522556740830087476088823431468942376252458612 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p50_7_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 3452328528576822489478141059433181629528606257244071354620349478123625984747797329603812848501211160952317093186595072831070041838176737750550166493836064931679508700722477713282474429050008335207253388407866356215990794521349720782257497401651234 (-1988139402982924854903/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p50_7 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p50_7_0

private theorem support_Hlawka330_advB2Span2Cap64p50_7 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p50_7.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p50_7_0_valid : leaf_Hlawka330_advB2Span2Cap64p50_7_0.Valid model_Hlawka330_advB2Span2Cap64p50_7 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p50_7) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p50_7_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p50_7 : tree_Hlawka330_advB2Span2Cap64p50_7.Valid model_Hlawka330_advB2Span2Cap64p50_7 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p50_7_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p50_7 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p50_7.orders model_Hlawka330_advB2Span2Cap64p50_7.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p50_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p50_7.orders model_Hlawka330_advB2Span2Cap64p50_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p50_7.orders model_Hlawka330_advB2Span2Cap64p50_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p50_7.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p50_7.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p50_7.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p50_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p50_7.signs i (model_Hlawka330_advB2Span2Cap64p50_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p50_7 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p50_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p50_7 valid_Hlawka330_advB2Span2Cap64p50_7

private def model_Hlawka330_advB2Span2Cap64p50_8 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 905564522556740830087476088823431468942376252458612 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p50_8_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 3441302107163320155161968503266481584441101636996610248024940987091883130173655143799434475026025228423965315777727425563950086808585315116339749583722964131006667788013845576833114235708728179193925928355465809473674752753893323670273398232326178 (-396357894013809813771/100000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p50_8 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p50_8_0

private theorem support_Hlawka330_advB2Span2Cap64p50_8 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p50_8.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p50_8_0_valid : leaf_Hlawka330_advB2Span2Cap64p50_8_0.Valid model_Hlawka330_advB2Span2Cap64p50_8 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p50_8) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p50_8_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p50_8 : tree_Hlawka330_advB2Span2Cap64p50_8.Valid model_Hlawka330_advB2Span2Cap64p50_8 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p50_8_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p50_8 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p50_8.orders model_Hlawka330_advB2Span2Cap64p50_8.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p50_8,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p50_8.orders model_Hlawka330_advB2Span2Cap64p50_8.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p50_8.orders model_Hlawka330_advB2Span2Cap64p50_8.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p50_8.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p50_8.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p50_8.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p50_8,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p50_8.signs i (model_Hlawka330_advB2Span2Cap64p50_8.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p50_8 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p50_8,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p50_8 valid_Hlawka330_advB2Span2Cap64p50_8

private def model_Hlawka330_advB2Span2Cap64p50_9 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 68763526818517928252071876997259411569742630076298772197674997904081861907508 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p50_9_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3540404169325428023746111212825931015550720284221401719040727676042527061999455699974069197600559169127929022788337956009077266788187680649760966191712117410537296910769163719420290910332985687762318389286009489819342189152788114483175158640017442 (-254942233756808893497/62500000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p50_9 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p50_9_0

private theorem support_Hlawka330_advB2Span2Cap64p50_9 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p50_9.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p50_9_0_valid : leaf_Hlawka330_advB2Span2Cap64p50_9_0.Valid model_Hlawka330_advB2Span2Cap64p50_9 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p50_9) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p50_9_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p50_9 : tree_Hlawka330_advB2Span2Cap64p50_9.Valid model_Hlawka330_advB2Span2Cap64p50_9 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p50_9_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p50_9 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p50_9.orders model_Hlawka330_advB2Span2Cap64p50_9.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p50_9,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p50_9.orders model_Hlawka330_advB2Span2Cap64p50_9.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p50_9.orders model_Hlawka330_advB2Span2Cap64p50_9.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p50_9.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p50_9.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p50_9.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p50_9,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p50_9.signs i (model_Hlawka330_advB2Span2Cap64p50_9.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p50_9 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p50_9,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p50_9 valid_Hlawka330_advB2Span2Cap64p50_9

private def model_Hlawka330_advB2Span2Cap64p50_10 : ChartReplay 128 5 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 795294907313645954210792365607615422451402550568308808005941382199585379048294572780594996057121254158845469612191754625527918556 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p50_10_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 16 2781277163777405496045706391777449940374638973986087604550956911971888952098673913697760270199984484937679331722748031815947539991188469941095201179161271858881603693657713014304690634762489259419103470544672252329378156328423490932602795684933632 (-212706207701663151/50000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p50_10 : ChartTree 5 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p50_10_0

private theorem support_Hlawka330_advB2Span2Cap64p50_10 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p50_10.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p50_10_0_valid : leaf_Hlawka330_advB2Span2Cap64p50_10_0.Valid model_Hlawka330_advB2Span2Cap64p50_10 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p50_10) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p50_10_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p50_10 : tree_Hlawka330_advB2Span2Cap64p50_10.Valid model_Hlawka330_advB2Span2Cap64p50_10 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p50_10_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p50_10 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p50_10.orders model_Hlawka330_advB2Span2Cap64p50_10.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p50_10,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p50_10.orders model_Hlawka330_advB2Span2Cap64p50_10.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p50_10.orders model_Hlawka330_advB2Span2Cap64p50_10.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p50_10.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p50_10.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p50_10.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p50_10,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p50_10.signs i (model_Hlawka330_advB2Span2Cap64p50_10.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p50_10 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p50_10,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p50_10 valid_Hlawka330_advB2Span2Cap64p50_10

private def model_Hlawka330_advB2Span2Cap64p50_11 : ChartReplay 128 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 15190401226258965744544190477719216186333439690434378293709581291778053799709290856116197738265307696164 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p50_11_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 2734821940725336861045464910291392436791953201101497039391461012956749713818400209966280782511170654410794207462905377738734112707523925848760065505899585915459930605850614007493846252732031473302135220457500597841323854185410035037483565422018560 (-5432752691366001039/1250000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p50_11 : ChartTree 4 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p50_11_0

private theorem support_Hlawka330_advB2Span2Cap64p50_11 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p50_11.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p50_11_0_valid : leaf_Hlawka330_advB2Span2Cap64p50_11_0.Valid model_Hlawka330_advB2Span2Cap64p50_11 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p50_11) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p50_11_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p50_11 : tree_Hlawka330_advB2Span2Cap64p50_11.Valid model_Hlawka330_advB2Span2Cap64p50_11 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p50_11_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p50_11 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p50_11.orders model_Hlawka330_advB2Span2Cap64p50_11.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p50_11,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p50_11.orders model_Hlawka330_advB2Span2Cap64p50_11.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p50_11.orders model_Hlawka330_advB2Span2Cap64p50_11.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p50_11.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p50_11.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p50_11.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p50_11,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p50_11.signs i (model_Hlawka330_advB2Span2Cap64p50_11.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p50_11 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p50_11,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p50_11 valid_Hlawka330_advB2Span2Cap64p50_11

private def model_Hlawka330_advB2Span2Cap64p50_12 : ChartReplay 128 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 5321890350845293913131491565718735595913209423190118403085839942844673981366748807532681602271081358424 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p50_12_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 3471117899277559832176154320837007295527568782209612435919045159769720835772079867089436882771999692965072082487559331216239345665547259150333838382222617312948454101808880499678930230800045602711886942349043298256610525464311232730902476852351011 (-1057517300026083493401/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p50_12 : ChartTree 4 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p50_12_0

private theorem support_Hlawka330_advB2Span2Cap64p50_12 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p50_12.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p50_12_0_valid : leaf_Hlawka330_advB2Span2Cap64p50_12_0.Valid model_Hlawka330_advB2Span2Cap64p50_12 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p50_12) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p50_12_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p50_12 : tree_Hlawka330_advB2Span2Cap64p50_12.Valid model_Hlawka330_advB2Span2Cap64p50_12 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p50_12_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p50_12 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p50_12.orders model_Hlawka330_advB2Span2Cap64p50_12.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p50_12,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p50_12.orders model_Hlawka330_advB2Span2Cap64p50_12.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p50_12.orders model_Hlawka330_advB2Span2Cap64p50_12.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p50_12.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p50_12.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p50_12.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p50_12,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p50_12.signs i (model_Hlawka330_advB2Span2Cap64p50_12.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p50_12 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p50_12,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p50_12 valid_Hlawka330_advB2Span2Cap64p50_12

private def model_Hlawka330_advB2Span2Cap64p50_13 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 2230708208832670093887333009291554636663357382186884 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p50_13_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 3299986955428092662373148032170577339629158807817576688539430744655343849152813938536438418547129551581209859844885625202223603715965321976441190181916703176648086010379509768038514067678831273224745377035103073563859513390631806705880583599652907 (-2143231645735892283591/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p50_13 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p50_13_0

private theorem support_Hlawka330_advB2Span2Cap64p50_13 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p50_13.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p50_13_0_valid : leaf_Hlawka330_advB2Span2Cap64p50_13_0.Valid model_Hlawka330_advB2Span2Cap64p50_13 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p50_13) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p50_13_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p50_13 : tree_Hlawka330_advB2Span2Cap64p50_13.Valid model_Hlawka330_advB2Span2Cap64p50_13 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p50_13_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p50_13 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p50_13.orders model_Hlawka330_advB2Span2Cap64p50_13.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p50_13,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p50_13.orders model_Hlawka330_advB2Span2Cap64p50_13.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p50_13.orders model_Hlawka330_advB2Span2Cap64p50_13.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p50_13.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p50_13.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p50_13.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p50_13,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p50_13.signs i (model_Hlawka330_advB2Span2Cap64p50_13.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p50_13 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p50_13,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p50_13 valid_Hlawka330_advB2Span2Cap64p50_13

private def model_Hlawka330_advB2Span2Cap64p50_14 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 172301113352711351373430077071067052845479313553584470003685283061733873976920 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p50_14_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 2821848358984155971574110064917636836241776730878195450864962979351596943532845288835989723011635388889845409090525485304403985026301714503941378380282090616407312360366736238808683994187185985738363753902605161252079650485339773874515292160606242 (-2119260098475050311593/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p50_14 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p50_14_0

private theorem support_Hlawka330_advB2Span2Cap64p50_14 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p50_14.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p50_14_0_valid : leaf_Hlawka330_advB2Span2Cap64p50_14_0.Valid model_Hlawka330_advB2Span2Cap64p50_14 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p50_14) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p50_14_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p50_14 : tree_Hlawka330_advB2Span2Cap64p50_14.Valid model_Hlawka330_advB2Span2Cap64p50_14 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p50_14_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p50_14 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p50_14.orders model_Hlawka330_advB2Span2Cap64p50_14.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p50_14,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p50_14.orders model_Hlawka330_advB2Span2Cap64p50_14.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p50_14.orders model_Hlawka330_advB2Span2Cap64p50_14.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p50_14.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p50_14.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p50_14.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p50_14,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p50_14.signs i (model_Hlawka330_advB2Span2Cap64p50_14.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p50_14 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p50_14,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p50_14 valid_Hlawka330_advB2Span2Cap64p50_14

private def model_Hlawka330_advB2Span2Cap64p50_15 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 70064661289333648456094963536099570090662340164472929473808010362264123328116 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p50_15_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3345076407633333209146860554141247359663436374541527842875883063631530216283051853282446711613414264924564223644447470960597077154518461959655495943760200790576514973609210195034079226940624953847976499542197364188879134727213108483620348683141154 (-50570030137790290581/12500000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p50_15 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p50_15_0

private theorem support_Hlawka330_advB2Span2Cap64p50_15 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p50_15.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p50_15_0_valid : leaf_Hlawka330_advB2Span2Cap64p50_15_0.Valid model_Hlawka330_advB2Span2Cap64p50_15 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p50_15) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p50_15_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p50_15 : tree_Hlawka330_advB2Span2Cap64p50_15.Valid model_Hlawka330_advB2Span2Cap64p50_15 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p50_15_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p50_15 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p50_15.orders model_Hlawka330_advB2Span2Cap64p50_15.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p50_15,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p50_15.orders model_Hlawka330_advB2Span2Cap64p50_15.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p50_15.orders model_Hlawka330_advB2Span2Cap64p50_15.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p50_15.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p50_15.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p50_15.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p50_15,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p50_15.signs i (model_Hlawka330_advB2Span2Cap64p50_15.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p50_15 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p50_15,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p50_15 valid_Hlawka330_advB2Span2Cap64p50_15

private def model_Hlawka330_advB2Span2Cap64p50_16 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 71404254016087004447077136134833318714117608854156573879616657324038019968724 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p50_16_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3295955020685366416168085099514321165018125026662898907834159064508150935434795217174304239603722698684901915798089850776937611917041760899194319276984023318684049588642751302341197465387591043697919470865186889812252925168811202049868221369024546 (-1964851211083950745107/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p50_16 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p50_16_0

private theorem support_Hlawka330_advB2Span2Cap64p50_16 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p50_16.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p50_16_0_valid : leaf_Hlawka330_advB2Span2Cap64p50_16_0.Valid model_Hlawka330_advB2Span2Cap64p50_16 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p50_16) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p50_16_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p50_16 : tree_Hlawka330_advB2Span2Cap64p50_16.Valid model_Hlawka330_advB2Span2Cap64p50_16 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p50_16_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p50_16 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p50_16.orders model_Hlawka330_advB2Span2Cap64p50_16.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p50_16,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p50_16.orders model_Hlawka330_advB2Span2Cap64p50_16.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p50_16.orders model_Hlawka330_advB2Span2Cap64p50_16.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p50_16.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p50_16.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p50_16.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p50_16,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p50_16.signs i (model_Hlawka330_advB2Span2Cap64p50_16.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p50_16 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p50_16,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p50_16 valid_Hlawka330_advB2Span2Cap64p50_16

private def model_Hlawka330_advB2Span2Cap64p50_17 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 2232333772055321222358108153646488818612070748551788 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p50_17_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 826459895398558256884622406167714669839538539338966970064143795254047218305474026722186806036561021801140732543862456552419378926222942402426241170243692333979627144537844452769666094368228560765601126383622540325194021812327649314 (-2143464325210116828483/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p50_17 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p50_17_0

private theorem support_Hlawka330_advB2Span2Cap64p50_17 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p50_17.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p50_17_0_valid : leaf_Hlawka330_advB2Span2Cap64p50_17_0.Valid model_Hlawka330_advB2Span2Cap64p50_17 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p50_17) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p50_17_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p50_17 : tree_Hlawka330_advB2Span2Cap64p50_17.Valid model_Hlawka330_advB2Span2Cap64p50_17 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p50_17_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p50_17 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p50_17.orders model_Hlawka330_advB2Span2Cap64p50_17.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p50_17,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p50_17.orders model_Hlawka330_advB2Span2Cap64p50_17.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p50_17.orders model_Hlawka330_advB2Span2Cap64p50_17.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p50_17.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p50_17.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p50_17.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p50_17,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p50_17.signs i (model_Hlawka330_advB2Span2Cap64p50_17.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p50_17 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p50_17,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p50_17 valid_Hlawka330_advB2Span2Cap64p50_17

private def model_Hlawka330_advB2Span2Cap64p50_18 : ChartReplay 128 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 21492432438448671936960120 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p50_18_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 15 679994580453613809398855749569009985564810795152886632125048381311812786713780672256480692621961698635572039996516032675417748586869935494836083508715541318649338652380950832456566021991712699444466777704406455795896702034225655808 (-86277728502778391271/20000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p50_18 : ChartTree 1 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p50_18_0

private theorem support_Hlawka330_advB2Span2Cap64p50_18 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p50_18.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p50_18_0_valid : leaf_Hlawka330_advB2Span2Cap64p50_18_0.Valid model_Hlawka330_advB2Span2Cap64p50_18 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p50_18) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p50_18_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p50_18 : tree_Hlawka330_advB2Span2Cap64p50_18.Valid model_Hlawka330_advB2Span2Cap64p50_18 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p50_18_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p50_18 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p50_18.orders model_Hlawka330_advB2Span2Cap64p50_18.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p50_18,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p50_18.orders model_Hlawka330_advB2Span2Cap64p50_18.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p50_18.orders model_Hlawka330_advB2Span2Cap64p50_18.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p50_18.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p50_18.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p50_18.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p50_18,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p50_18.signs i (model_Hlawka330_advB2Span2Cap64p50_18.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p50_18 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p50_18,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p50_18 valid_Hlawka330_advB2Span2Cap64p50_18
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (17/5 : ℝ)≤p) (hb : p≤(69/20 : ℝ))
    (i : Fin 19) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 19 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]]]
    let S : Fin 19 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,false],![false,true,false]],![![true,true,true],![false,true,false],![true,false,false]],![![true,true,true],![false,true,false],![false,false,false]],![![true,true,true],![false,false,false],![true,true,true]],![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![false,false,false],![true,true,true]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,false,false]]]
    OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p50_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p50_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p50_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p50_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p50_4 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p50_5 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p50_6 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p50_7 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p50_8 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p50_9 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p50_10 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p50_11 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p50_12 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p50_13 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p50_14 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p50_15 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p50_16 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p50_17 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p50_18 p ha hb X h

#print axioms solution
