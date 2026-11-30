-- Prove2me | solution 1 for Hlawka330.advB2Span2Cap64p3
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:26:12.747426+00:00
-- url     : https://prove2.me/submissions/05add4f1-359e-4b77-abc3-3f7b55f6260f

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
private def cap_Hlawka330_advB2Span2Cap64p3_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5395607/100000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p3_0_0_valid : cap_Hlawka330_advB2Span2Cap64p3_0_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p3_0_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p3_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p3_0_1_valid : cap_Hlawka330_advB2Span2Cap64p3_0_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p3_0_1) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p3_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(1268841/25000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p3_0_2_valid : cap_Hlawka330_advB2Span2Cap64p3_0_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p3_0_2) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p3_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(19915681/50000000:ℚ),(1268841/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p3_0_3_valid : cap_Hlawka330_advB2Span2Cap64p3_0_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p3_0_3) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p3_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3355939925491/5000000000000:ℚ),(38116687/100000000:ℚ),(38116687/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p3_0_4_valid : cap_Hlawka330_advB2Span2Cap64p3_0_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p3_0_4) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p3_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3630906925491/5000000000000:ℚ),(27118007/100000000:ℚ),(38116687/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p3_0_5_valid : cap_Hlawka330_advB2Span2Cap64p3_0_5.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p3_0_5) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(3760177059773/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(3760177059773/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p3_0_6 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(582070203489/1000000000000:ℚ),(24557683/50000000:ℚ),(6788577/20000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p3_0_6_valid : cap_Hlawka330_advB2Span2Cap64p3_0_6.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p3_0_6) (p:=(17/5:ℚ)) (caps:=![⟨(3760177059773/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(3760177059773/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p3_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(863841/4000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p3_0_7_valid : cap_Hlawka330_advB2Span2Cap64p3_0_7.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p3_0_7) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p3_0 : ChartReplay 128 90 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,true,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 49429784586986599427501666733490202276048847514583465899791603315027584191934101987191812193865773382126917452969479261655429008195407543439812888721242348581524348459189505613605626426807130496796286044299085660773596794194479451604496911410700673592968512549801135503244931888113987775669354980378245005040258382342385486967118480768234758292424711357592788665915595746410340808310158693879300038256518970012218004504549079355088759308749521667468826168380908740202126742169382181515566080707960989096562435570312100737261931088420133966881186014859385460595765686623309538143613943132020966378004376058465664947098558066844499234748103247685691125749038621606871950701744674934936822019497408727900884511381368677683758925790639093745606296234854050038900542489419946111708681224773160459109670046375640548038897669247545869441743851301126786060464504777435796927195274760609738495548599309596247256983398539969236047032286560194959884115167160403361789474691125735837864410352854629904403530611006299939161801087425884168278686041309078381321201896759308498745090775046834670750089008546338782481268531837161178391234494666410261063419375706422458186435348086610092681218593208082767399273143392327244436974600748510357890392742177257537548940289556331425757821451306176393004973290977514690276187496298579013754601036741685652797297368280760041677463863272729771960772388963850515000223278163244351984707548370582658473293477064996160488464624352652626959673179453979333623085034892947651484179414435697490795974605213542521729330277432913796556874567636994913724518462470535321541836748629186261257347233143910774670826654038233216696760012621615504634784838430256267020324296199761189122822336751941933207602335132073621020187421929766663921272871476840772047923499995212737223066710656305640520274869667436156383095550983911153700615906238155330594302650287062005825104113305943723065054329682657784773668499724410163038474430984537401347420942632590156127791140221418782913248437890349893016901637651943820135086617777170448257448181585580060516250079244289245060750020252732829098319979264348651961785563788523908714778211159381923388093760072958429999734042120558064783664789006683324693289548307420017523955807337887695563806444771572591308309362056392633802174366534863312887970862087077030792230048341946196405848762 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p3_0_0,cap_Hlawka330_advB2Span2Cap64p3_0_1,cap_Hlawka330_advB2Span2Cap64p3_0_2,cap_Hlawka330_advB2Span2Cap64p3_0_3,cap_Hlawka330_advB2Span2Cap64p3_0_4,cap_Hlawka330_advB2Span2Cap64p3_0_5,cap_Hlawka330_advB2Span2Cap64p3_0_6,cap_Hlawka330_advB2Span2Cap64p3_0_7]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p3_0_0 : ReplayLeaf 90 8 := (decodeReplayLeaf 14 2017210785157881586441719958575800736225286438865525023337867763991313530565372750618194001158898314336957310883070867207060128615766311898569314433827404944115677753577866387280352045253768611880058843262080188672 (-10840920084053545179/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_0_1 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 276816811433890367039134367793002403393914215108555002510146367347421029863352866426297700556894299921926411439468527614572289066647221059255148948618873072396590663857038678212465165472295753938408256878741635925972238880677637270497381513101568 (-13373618623883511/3125000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_0_2 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 358075266973611090053630365510577918437828047258658185749388691695122536011369192891046498960988238763359439471414534473325363235895454810706927345524898905485792117996962026367650502192019779826565857872003037119961237078386059740007684345794819 (-2195426111137761138249/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_0_3 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 637642998299523098312639760688466561446753058311754883201367134958734599664193768180669187339180126483565243299684565691326394610163826460278826133421472185615478698287572208946326994321593557119729578628702403954045653161444342040899456752615683 (-2117539630005931307229/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_0_4 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 346950205830979074470650571678966515286190210965623266046836906641346693278816462159151299987178929021938139426478424695086032620092363159087697742474479821783140888042801350658452141947197913301187014237986870848621661286593496697546066239004928 (-1098887707672516844007/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_0_5 : ReplayLeaf 90 8 := (decodeReplayLeaf 11 1636377096188901498933577455103863378792131639320787813620718992751452115090699708207368763423623861532511635125339929341906391710837281941285557974227548679557728370947 (-536386708681307176251/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_0_6 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 1996633828890056511220513768839882599159634409920628395055572650898599764386302051484769169815413805776320154495266359574010464651825738915939778717172312293284411941027200961989412873928855823096435904476972919850300580838091162155034830133014784 (-1101963945418308557721/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_0_7 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 542756553840221548223383411716038791722903487726200907844685567339094438119743842002645854663785959791447606361641238945663851185666073388198889147416879973861231642557047372936835985037024027605376202880715141108277957813478215953315767605084416 (-1092892144351287671397/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_0_8 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 525557374347068577197366387258787441181248935803747536585743696799200153381129025411134869498125827729821379360503200950230548545039738745895411537015761771674263594360721339618197144675985335496293924505882000538079491853674458460158789869998336 (-8730805070784777/2000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_0_9 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 2812061172424844788612822185190062914154190408704932451942736339148439934115817245900889652977339706060586985861811968796474532099419974488354766635764024779663591645932100574964911493353693371313833680840131191564222761174236238688347920727183616 (-2186851043223827701179/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_0_10 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 838911231537235887665672587008199974409320785358914409227835572208473150186756040238367786080700350091056474032027737213713462963624823251416864643442921523343448043299315238908198794629869660026120696956257806511079607853847547552695291747229952 (-55030362558352076133/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_0_11 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 1168510533781202410678037178935045498238159515448467818685218087091241212222923508394040986050204730939656124944891549208921175094292517181435430781376616204610071094093782689337045204273561730024444509336762723221689089003449935881847926106292483 (-1100870937938404702107/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_0_12 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 317674470791939326290985106607042543756209334612622986842412466104942782373566883992452601953426247365109578565730398284376924105498821164169419408724383081623325260326974855087739368846223100763505267472745885555309610976482939555748437259645057 (-214288766901499611693/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_0_13 : ReplayLeaf 90 8 := (decodeReplayLeaf 14 28658982367117253185028866598436062988952939513817259578159769186030700761057130792126870599537012336723300443102572282359621789900677054689893391937738913131035570376611032772397597228646100690341488223357282746626 (-42500887517660753277/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_0_14 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 1722820073081092345800215050889709252793413155071196547884439235945696525461879990158920553844475895490855641351740532909858460149125168147603649042169196409393727538936250429650871456127960328501330380348808485088681465102230419277330303522636036 (-2202713520642244137819/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_0_15 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 576540439668377735258954270778397082321332083252658202945122043415250882109059367628592012190563541052766077427020513014997342973569906528589293212406731825638118963859844372704225595981956458885135674058825757149180725939903212736228856641888517 (-2185922405688906866073/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_0_16 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 501464379572916407524231102592645397146138687259654478263273355014356447587461852674864272161516336669988878468240781082970997524546581828295351187256154467798482103489748594847199521417244156010161122097919550745519932356289382745398404286771462 (-87307371801873577653/20000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_0_17 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 2228896894637785860865942395467661211411668909334720162960948803949877310760505587199363552692209915211235178569126037082928154918922627298590209388488068802641502782968533560865230892974701484059881210656219175303378457093151915412876789102567684 (-54691991816080199277/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_0_18 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 840949976950089000831686672130730948989117678978409168442210414586896013802055626592108340569842930469624566489764266564758496955989249746207964642667942345612452047948264057397423779960337476196113775907000727274025606680789117259650817941127428 (-550196623720622538717/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_0_19 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 1109470214895013024615446315094601229844344431288899925561012433925839951957657052197141991262846995629182092390790613118271752555081978740554084192962051375883218437901676228993979710650517806955291784630630718397059128666400751086456907828240644 (-275296703413809212973/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_0_20 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 161432734326327265410289556174103191497086032712640811861943072955457030729552173113610215901293389609748507995084446635326295253861097519950176213728557948593661997844335241547633287396068343178724613175890026873789646579061993095206264269881607 (-1101366046707940567977/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_0_21 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 35650175226933113960015934950017861771549191287889914789304158751175301277253231631023752498311632377523552308423733036911481964944346667986932121105019262359577410384996415536191824393588138546790144331628406308869320896273624987810908158361730 (-539445315440971254939/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_0_22 : ReplayLeaf 90 8 := (decodeReplayLeaf 12 5056143392111483933251550071575585012217048161057888403444940457895127544937231749561068296798292639817366024844190581281355369120604160625230833982358719707201067662306921575001555204 (-2164256273755927963473/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p3_0 : ChartTree 90 8 :=
  .split 0 true
    (.split 1 false
      (.split 0 false
        (.split 1 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p3_0_0)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p3_0_1))
        (.split 1 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p3_0_2)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p3_0_3)))
      (.split 1 true
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p3_0_4)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p3_0_5))
        (.split 0 false
          (.split 2 true
            (.split 2 false
              (.leaf leaf_Hlawka330_advB2Span2Cap64p3_0_6)
              (.split 1 false
                (.leaf leaf_Hlawka330_advB2Span2Cap64p3_0_7)
                (.leaf leaf_Hlawka330_advB2Span2Cap64p3_0_8)))
            (.split 2 false
              (.leaf leaf_Hlawka330_advB2Span2Cap64p3_0_9)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p3_0_10)))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p3_0_11))))
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p3_0_12)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p3_0_13))
        (.split 1 false
          (.split 2 true
            (.split 2 false
              (.leaf leaf_Hlawka330_advB2Span2Cap64p3_0_14)
              (.split 0 false
                (.leaf leaf_Hlawka330_advB2Span2Cap64p3_0_15)
                (.leaf leaf_Hlawka330_advB2Span2Cap64p3_0_16)))
            (.split 2 false
              (.leaf leaf_Hlawka330_advB2Span2Cap64p3_0_17)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p3_0_18)))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p3_0_19)))
      (.split 1 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p3_0_20)
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p3_0_21)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p3_0_22))))

private theorem support_Hlawka330_advB2Span2Cap64p3_0 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p3_0.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p3_0_0_valid : leaf_Hlawka330_advB2Span2Cap64p3_0_0.Valid model_Hlawka330_advB2Span2Cap64p3_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p3_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_0_1_valid : leaf_Hlawka330_advB2Span2Cap64p3_0_1.Valid model_Hlawka330_advB2Span2Cap64p3_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p3_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_0_2_valid : leaf_Hlawka330_advB2Span2Cap64p3_0_2.Valid model_Hlawka330_advB2Span2Cap64p3_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p3_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_0_3_valid : leaf_Hlawka330_advB2Span2Cap64p3_0_3.Valid model_Hlawka330_advB2Span2Cap64p3_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p3_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_0_4_valid : leaf_Hlawka330_advB2Span2Cap64p3_0_4.Valid model_Hlawka330_advB2Span2Cap64p3_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p3_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_0_5_valid : leaf_Hlawka330_advB2Span2Cap64p3_0_5.Valid model_Hlawka330_advB2Span2Cap64p3_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p3_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_0_6_valid : leaf_Hlawka330_advB2Span2Cap64p3_0_6.Valid model_Hlawka330_advB2Span2Cap64p3_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p3_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_0_7_valid : leaf_Hlawka330_advB2Span2Cap64p3_0_7.Valid model_Hlawka330_advB2Span2Cap64p3_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 2 false true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p3_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_0_8_valid : leaf_Hlawka330_advB2Span2Cap64p3_0_8.Valid model_Hlawka330_advB2Span2Cap64p3_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 2 false true).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p3_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_0_9_valid : leaf_Hlawka330_advB2Span2Cap64p3_0_9.Valid model_Hlawka330_advB2Span2Cap64p3_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p3_0_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_0_10_valid : leaf_Hlawka330_advB2Span2Cap64p3_0_10.Valid model_Hlawka330_advB2Span2Cap64p3_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p3_0_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_0_11_valid : leaf_Hlawka330_advB2Span2Cap64p3_0_11.Valid model_Hlawka330_advB2Span2Cap64p3_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p3_0_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_0_12_valid : leaf_Hlawka330_advB2Span2Cap64p3_0_12.Valid model_Hlawka330_advB2Span2Cap64p3_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p3_0_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_0_13_valid : leaf_Hlawka330_advB2Span2Cap64p3_0_13.Valid model_Hlawka330_advB2Span2Cap64p3_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p3_0_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_0_14_valid : leaf_Hlawka330_advB2Span2Cap64p3_0_14.Valid model_Hlawka330_advB2Span2Cap64p3_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p3_0_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_0_15_valid : leaf_Hlawka330_advB2Span2Cap64p3_0_15.Valid model_Hlawka330_advB2Span2Cap64p3_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p3_0_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_0_16_valid : leaf_Hlawka330_advB2Span2Cap64p3_0_16.Valid model_Hlawka330_advB2Span2Cap64p3_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false true).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p3_0_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_0_17_valid : leaf_Hlawka330_advB2Span2Cap64p3_0_17.Valid model_Hlawka330_advB2Span2Cap64p3_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true true).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p3_0_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_0_18_valid : leaf_Hlawka330_advB2Span2Cap64p3_0_18.Valid model_Hlawka330_advB2Span2Cap64p3_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true true).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p3_0_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_0_19_valid : leaf_Hlawka330_advB2Span2Cap64p3_0_19.Valid model_Hlawka330_advB2Span2Cap64p3_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p3_0_19 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_0_20_valid : leaf_Hlawka330_advB2Span2Cap64p3_0_20.Valid model_Hlawka330_advB2Span2Cap64p3_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p3_0_20 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_0_21_valid : leaf_Hlawka330_advB2Span2Cap64p3_0_21.Valid model_Hlawka330_advB2Span2Cap64p3_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p3_0_21 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_0_22_valid : leaf_Hlawka330_advB2Span2Cap64p3_0_22.Valid model_Hlawka330_advB2Span2Cap64p3_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p3_0_22 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p3_0 : tree_Hlawka330_advB2Span2Cap64p3_0.Valid model_Hlawka330_advB2Span2Cap64p3_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p3_0_0_valid,leaf_Hlawka330_advB2Span2Cap64p3_0_1_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p3_0_2_valid,leaf_Hlawka330_advB2Span2Cap64p3_0_3_valid⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p3_0_4_valid,leaf_Hlawka330_advB2Span2Cap64p3_0_5_valid⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p3_0_6_valid,⟨leaf_Hlawka330_advB2Span2Cap64p3_0_7_valid,leaf_Hlawka330_advB2Span2Cap64p3_0_8_valid⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p3_0_9_valid,leaf_Hlawka330_advB2Span2Cap64p3_0_10_valid⟩⟩,leaf_Hlawka330_advB2Span2Cap64p3_0_11_valid⟩⟩⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p3_0_12_valid,leaf_Hlawka330_advB2Span2Cap64p3_0_13_valid⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p3_0_14_valid,⟨leaf_Hlawka330_advB2Span2Cap64p3_0_15_valid,leaf_Hlawka330_advB2Span2Cap64p3_0_16_valid⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p3_0_17_valid,leaf_Hlawka330_advB2Span2Cap64p3_0_18_valid⟩⟩,leaf_Hlawka330_advB2Span2Cap64p3_0_19_valid⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p3_0_20_valid,⟨leaf_Hlawka330_advB2Span2Cap64p3_0_21_valid,leaf_Hlawka330_advB2Span2Cap64p3_0_22_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p3_0 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p3_0.orders model_Hlawka330_advB2Span2Cap64p3_0.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p3_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p3_0.orders model_Hlawka330_advB2Span2Cap64p3_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p3_0.orders model_Hlawka330_advB2Span2Cap64p3_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p3_0.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p3_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p3_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p3_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p3_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p3_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p3_0_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p3_0_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p3_0_7_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p3_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p3_0.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p3_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p3_0.signs i (model_Hlawka330_advB2Span2Cap64p3_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p3_0 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p3_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p3_0 valid_Hlawka330_advB2Span2Cap64p3_0
private def cap_Hlawka330_advB2Span2Cap64p3_1_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5395607/100000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p3_1_3_valid : cap_Hlawka330_advB2Span2Cap64p3_1_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p3_1_3) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p3_1 : ChartReplay 128 65 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,true,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 308230786502354691035928665652835546001580965788389144961456758665352850968224505066287349260298398117943405851182273101918277112912227043851485486449077163620960250154952997747031158500971613887642332140354838480727575175902858988628328410400331550756050198477505615916404999334788902640441971412645261867765164841011505051260281802600983444931937007757908018122765985540651076058441516320933634043264046232446678622548240354363498773916895447916961610599759101557468851886966405368966141814692136592400117680890244990227714581760051580068196609403299145286845060779317166257322551606279263158305233429660914489511763295608881048992056163022697237601021448206653764156251120126093801610283337326746300638343110230950970604066716938652857602045305951176453763853265786083418600645983200124685623729956090243678157977862970187161013805155878502018411246524844544195458655524715272156124985221430048320847149251605930053120074747322635062626233688144918187549137982579052701110733438135134517946322455638467573000916858200515412646317022956418783536581664539074623491031002688226914357427538077189492222986083646069071075964580877617871430179528367040483295328438206599331163236939452028292232878903696555919167400029905206838084205666884420420623569862356851904786789865227924346481768828810270794829275200274065613753796017062607301286683249213067922046101480371542704020706126844316427880736177165845692610329799512994540654337361886621979944560348567269255333146400283940919596888903904756840311670218150421877290121319592813587740507068212067063566379889874051130564041745113383053783603635684141165746599125332119960143767573088255872003480513374216331180264167012589469266799583 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p3_0_0,cap_Hlawka330_advB2Span2Cap64p3_0_1,cap_Hlawka330_advB2Span2Cap64p3_0_2,cap_Hlawka330_advB2Span2Cap64p3_1_3,cap_Hlawka330_advB2Span2Cap64p3_0_3,cap_Hlawka330_advB2Span2Cap64p3_0_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p3_1_0 : ReplayLeaf 65 6 := (decodeReplayLeaf 12 3320408677008737045327469085863796434547532621754268739491794585750478967912122763746368942599851439153312888422959664721416128876322447611389755754784657160834270453918549846995173632 (-5371213908617843889/1250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_1_1 : ReplayLeaf 65 6 := (decodeReplayLeaf 16 1274659567180815636941694448099342880571501438749871950003558023204217539043831020701731676070156178472635518272870113362231751228209937379804270482784279338692276249646535321581050876123024530588290040579264850514273145089982378731906468251369728 (-1061001778441390692453/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_1_2 : ReplayLeaf 65 6 := (decodeReplayLeaf 15 4763722795991286769776578863991372013710944572045703568063768181865552567783222533994334471494294562772104026955204410384417673567426188926445264940313185785027279896518657530051895900060024845371872978185273888880320964320571521 (-10987792075813507167/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_1_3 : ReplayLeaf 65 6 := (decodeReplayLeaf 16 363480968971097772849740555730880114876084053079607311881433230042184391586639401456781122811676751362498080655916095607077659715313674038883664516611731137009103487002025548942882844406669658033831916664259832011858751692468675031470102756901120 (-2188031143431193843917/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_1_4 : ReplayLeaf 65 6 := (decodeReplayLeaf 16 214292975945148683992486906457013421395827717169446146537135723791059414625053298701238183108043269889890729365968516387646067639648805209100830943713809500350413630936511619978473822787053663144274667044254156885897110803437800439479383641411714 (-10566654252895421301/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_1_5 : ReplayLeaf 65 6 := (decodeReplayLeaf 16 2995793152830436450948179064089668767883653932712863163762834940503430034050204327531278742447464022186022076561517770017403945389360669914591216339932679606578825979770998797514491208729994393286977168018300821165044592980254514408315613313696000 (-2164935198540115511319/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_1_6 : ReplayLeaf 65 6 := (decodeReplayLeaf 16 1164269884977341894566504658882600732428662721960157014350586385795530323545704540971728772144883299062742759198417146661647439403845787995683405591384099054843239497430190317952296065259988146781683363267675639190599791780252550171068688839667842 (-10707744754182564753/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_1_7 : ReplayLeaf 65 6 := (decodeReplayLeaf 16 362539632871081731890115011378516994624115391028982994842842874093613832670304271980899997819170646182846090798038930545917752560773616099872537999301319020354967923146555472429286458715175805882015145283849154968324163621501222269692987832733826 (-273499951250806125957/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_1_8 : ReplayLeaf 65 6 := (decodeReplayLeaf 16 207301588859205516168228993393894396359308130462189358954935711975587865002886889219464176006949487931900798565963932062424491722674720860161771085194708607145927610970459423971632916289326802073252362169739757061267276101840808026289587826917636 (-528342835942955823/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_1_9 : ReplayLeaf 65 6 := (decodeReplayLeaf 16 2839571159938808363486504414903566374152629485185948478157121489842276132635388033450003022901630885459314269553226201172502904315284028949433700193480511419595802926906284348671609985215538857485745328741695004089886894171986488821451197703979269 (-1082599073858199622257/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_1_10 : ReplayLeaf 65 6 := (decodeReplayLeaf 16 1286339740524984842961984156387485239373460021685759616788897842904681372604422675201981698822195933919426964847506560081237655919959078641476374649280397592236937146833850330144444707321647336149487951920425894527654948393343914056675633210523909 (-2141596559145990577359/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_1_11 : ReplayLeaf 65 6 := (decodeReplayLeaf 11 751322431362593302410951967292832525528112354220693457257705005146646302601828708203374258633918438570601891144454784110269853529642045654533450943646258496183840735492 (-10592403669222734607/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_1_12 : ReplayLeaf 65 6 := (decodeReplayLeaf 16 1144183481281683783355406388303330531361391347379263600847801424636033706043607392982824673898592931971849795431377220896815797380648979987046792314938114352731421662125929654190966013427487995905709563930419115885508707369858234509758016320569605 (-2168304258116981790597/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_1_13 : ReplayLeaf 65 6 := (decodeReplayLeaf 16 1440099803509653919911568278810199903685039622119093016326378556861700158332004061434362671597212784187427696595127626036478869934198740717710520671865565252508203775699823449938426212552751993429935789879825770686883137684368108482505637497340164 (-27049445239100571/6250000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_1_14 : ReplayLeaf 65 6 := (decodeReplayLeaf 12 12301820736690728565383630339616513347066659716160835533353728526686171727592511305389061305708270310043066952171231572004591362009166849558900993969503803975647789367654179781152801029 (-10878719678731164537/2500000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p3_1 : ChartTree 65 6 :=
  .split 0 false
    (.split 1 false
      (.split 0 true
        (.split 1 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p3_1_0)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p3_1_1))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p3_1_2))
      (.split 1 true
        (.split 0 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p3_1_3)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p3_1_4))
        (.split 0 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p3_1_5)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p3_1_6))))
    (.split 1 false
      (.split 0 true
        (.split 1 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p3_1_7)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p3_1_8))
        (.split 1 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p3_1_9)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p3_1_10)))
      (.split 1 true
        (.split 0 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p3_1_11)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p3_1_12))
        (.split 0 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p3_1_13)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p3_1_14))))

private theorem support_Hlawka330_advB2Span2Cap64p3_1 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p3_1.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p3_1_0_valid : leaf_Hlawka330_advB2Span2Cap64p3_1_0.Valid model_Hlawka330_advB2Span2Cap64p3_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p3_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_1_1_valid : leaf_Hlawka330_advB2Span2Cap64p3_1_1.Valid model_Hlawka330_advB2Span2Cap64p3_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p3_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_1_2_valid : leaf_Hlawka330_advB2Span2Cap64p3_1_2.Valid model_Hlawka330_advB2Span2Cap64p3_1 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p3_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_1_3_valid : leaf_Hlawka330_advB2Span2Cap64p3_1_3.Valid model_Hlawka330_advB2Span2Cap64p3_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p3_1_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_1_4_valid : leaf_Hlawka330_advB2Span2Cap64p3_1_4.Valid model_Hlawka330_advB2Span2Cap64p3_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p3_1_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_1_5_valid : leaf_Hlawka330_advB2Span2Cap64p3_1_5.Valid model_Hlawka330_advB2Span2Cap64p3_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p3_1_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_1_6_valid : leaf_Hlawka330_advB2Span2Cap64p3_1_6.Valid model_Hlawka330_advB2Span2Cap64p3_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p3_1_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_1_7_valid : leaf_Hlawka330_advB2Span2Cap64p3_1_7.Valid model_Hlawka330_advB2Span2Cap64p3_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p3_1_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_1_8_valid : leaf_Hlawka330_advB2Span2Cap64p3_1_8.Valid model_Hlawka330_advB2Span2Cap64p3_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p3_1_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_1_9_valid : leaf_Hlawka330_advB2Span2Cap64p3_1_9.Valid model_Hlawka330_advB2Span2Cap64p3_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p3_1_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_1_10_valid : leaf_Hlawka330_advB2Span2Cap64p3_1_10.Valid model_Hlawka330_advB2Span2Cap64p3_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p3_1_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_1_11_valid : leaf_Hlawka330_advB2Span2Cap64p3_1_11.Valid model_Hlawka330_advB2Span2Cap64p3_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p3_1_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_1_12_valid : leaf_Hlawka330_advB2Span2Cap64p3_1_12.Valid model_Hlawka330_advB2Span2Cap64p3_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p3_1_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_1_13_valid : leaf_Hlawka330_advB2Span2Cap64p3_1_13.Valid model_Hlawka330_advB2Span2Cap64p3_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p3_1_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_1_14_valid : leaf_Hlawka330_advB2Span2Cap64p3_1_14.Valid model_Hlawka330_advB2Span2Cap64p3_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p3_1_14 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p3_1 : tree_Hlawka330_advB2Span2Cap64p3_1.Valid model_Hlawka330_advB2Span2Cap64p3_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p3_1_0_valid,leaf_Hlawka330_advB2Span2Cap64p3_1_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p3_1_2_valid⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p3_1_3_valid,leaf_Hlawka330_advB2Span2Cap64p3_1_4_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p3_1_5_valid,leaf_Hlawka330_advB2Span2Cap64p3_1_6_valid⟩⟩⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p3_1_7_valid,leaf_Hlawka330_advB2Span2Cap64p3_1_8_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p3_1_9_valid,leaf_Hlawka330_advB2Span2Cap64p3_1_10_valid⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p3_1_11_valid,leaf_Hlawka330_advB2Span2Cap64p3_1_12_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p3_1_13_valid,leaf_Hlawka330_advB2Span2Cap64p3_1_14_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p3_1 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p3_1.orders model_Hlawka330_advB2Span2Cap64p3_1.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p3_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p3_1.orders model_Hlawka330_advB2Span2Cap64p3_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p3_1.orders model_Hlawka330_advB2Span2Cap64p3_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p3_1.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p3_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p3_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p3_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p3_1_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p3_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p3_0_4_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p3_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p3_1.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p3_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p3_1.signs i (model_Hlawka330_advB2Span2Cap64p3_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p3_1 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p3_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p3_1 valid_Hlawka330_advB2Span2Cap64p3_1
private def model_Hlawka330_advB2Span2Cap64p3_2 : ChartReplay 128 67 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,true,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 1909262395303435438616503205291004962179443395028555452561130380680615373101327535598908780109681014606653662588473360979944527961198705343915368350529204702524828423707253081389245720249192963856980984819538690640971538888926538107059094003082954255523565618969375205896915970426522082611950251007251079333010664550235921126261412908683142972202530406211441488276810192470959509546958673911104634791838980010413893708123809958774815411922994899417026222633402433810585045443743433965416504902456660979081723022271759099101279976861602606622775218842206919358250264831368714365302162214235248340844149064924381819797686016778757664360350356656527998035246037413700793975703983175120290974287172033605179852517338766351939722998154926078848817560614503736141756123557563362080838054026352246180084882707215439767923451937699154633531640635503975295173659565791343360341546839299016806869397045220642301689594033687001798197296943355214397413893065190260514779197319227082053992427914549897262554315112325611143083012728950874175304547182606815982891157363870335577803415727730278634359613104045305288080751091316505883644991932992264040880966531093785943407744968224295891464185646997686666138795199959140748753249996492746087518859188578172130597230603983580874918721926479302133792261042439294555192753320399036227413546497614206188240601742442457301938046617624134515797804371681413553865592513503780267534209208246591553964796800720850166220662412781195596364015769945286308572224547735362858620790684176499271855441375453723715310470821718257621326676701424737096818482666857288041546750815128555614709515897196257044691525931550970663877235634478788996652338386079138962154975408280686308186589057099374824821374361201674061549419 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p3_0_0,cap_Hlawka330_advB2Span2Cap64p3_0_1,cap_Hlawka330_advB2Span2Cap64p3_0_2,cap_Hlawka330_advB2Span2Cap64p3_1_3,cap_Hlawka330_advB2Span2Cap64p3_0_3,cap_Hlawka330_advB2Span2Cap64p3_0_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p3_2_0 : ReplayLeaf 67 6 := (decodeReplayLeaf 12 7382400403837770515479100634607141461163188865112410841294230061068693151265449391452153217257624914300065543590586853348836562936042752041040783392338694887682262420285018570139042048 (-5403142778484148401/1250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_2_1 : ReplayLeaf 67 6 := (decodeReplayLeaf 16 1288297271605799817135885459098993693088255926237104066228933270697902380001720680361776360642118854225294013071315892736053980088732816250250049122855329047191267791612345006975690198948490775900274182741452807297964819919559584179714180396064897 (-10640654107813152093/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_2_2 : ReplayLeaf 67 6 := (decodeReplayLeaf 15 352546675384110269274427141448138585677271546105662214867215501862951586739637702377507587922205231609839337955815109368478394721625058813722487140247911502590280555555143787316940329884014346420792223516046202600800693534117728515 (-1102334238278290631907/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_2_3 : ReplayLeaf 67 6 := (decodeReplayLeaf 16 343878152603411703605705839297407361466169299034070851953508433245679703043382989600884686441832059124115081206210181728426371364477013208438023760301081435718060123591879734477183964884633002576111729015629515724810380622937088497124881490428160 (-1098012982672801983897/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_2_4 : ReplayLeaf 67 6 := (decodeReplayLeaf 16 216490816014861154298498258810361678374654290037933830182178992261664311067710162244581676382539124285127627499069894176649123501718537467408311505980204369624553444168187510871908459100316570466333564636553970792757910487171831002956991222947970 (-2143421455173917928801/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_2_5 : ReplayLeaf 67 6 := (decodeReplayLeaf 16 2894593427096697686861141812632272385002497569736095650951964578287791037539977079280256973227909717315717695143212215811695365253145641071642576793697614661252828637989371058202787065688578914919767657051884034131207841196962029422856642074444032 (-2179496135172409172097/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_2_6 : ReplayLeaf 67 6 := (decodeReplayLeaf 16 1781899488411280787802800948023950084513370038292359385326570741120906926660506488246297743399122669322536701835788087445136401838838418093042389607477632872563666847366656121541643583817294961111092873521695533284971027289031693479199788376469633 (-1081988325755628007293/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_2_7 : ReplayLeaf 67 6 := (decodeReplayLeaf 16 352243801835813093887203016177205615688605799219237569197820627891067531422042748082930622889532006427496266649762828529504531069891723965236340214489480043304484839911513601989669195882754555624364422960128232078983413146603755357939088922898692 (-1097547147172887535029/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_2_8 : ReplayLeaf 67 6 := (decodeReplayLeaf 11 996189227075707488493975621430602206518192111788400682606575180767254859543413303483419161820252099239581922769515524608080607613423662552426925853967146932871213023492 (-2155733936700483732093/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_2_9 : ReplayLeaf 67 6 := (decodeReplayLeaf 16 2734639481971030112379332641577462973258285882522119075916037362477380403683092833660212973047732335275199170009047321126416574669534573106431892799332749746074827544883955564937325285896806191876356868692522761527545047303324429311836548029153541 (-217923757310121267/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_2_10 : ReplayLeaf 67 6 := (decodeReplayLeaf 16 1157936078720978792706713442917499937083187826645142089128556066392704919733366852797477726954057913341651676883136905231732988126015837288512180946552800446855994112968143090947494438149323489791982474809130187914853267979137170218025547896127749 (-2187770990466086057187/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_2_11 : ReplayLeaf 67 6 := (decodeReplayLeaf 16 296111258180986520857323365679781379365258465501663152859899930395044735598886224170262196460276192453639922875887284002536871454894497266057184110426080892696954161302334103149276316585409854765529479737644527126964894837351429847860363990798596 (-2143389236332573927431/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_2_12 : ReplayLeaf 67 6 := (decodeReplayLeaf 16 1194715882596283045320738257322924792964552522516570329670143213888430293351581749614569115459034775371922217481328182103040790645541458017192082722993430683622169985286655293419588733653332346054021348880883865871733525811820846966976433976967428 (-437609834821190185839/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_2_13 : ReplayLeaf 67 6 := (decodeReplayLeaf 16 1372558339254033407532095465977893928518053861442461002377110762989653837013064441052842046068079638597262716417908333765045486840251024359302642109038068077671931690383093953547133933569054917008065465623439536117068406873071215365211542741516549 (-1083208756866142694649/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p3_2_14 : ReplayLeaf 67 6 := (decodeReplayLeaf 12 2798207757508241964405884151306479981661946008550090039976122306015249446656773713053601621937759906918853089014859337778892208978378584557638934963646685784252670672995165051911864581 (-2196716648723053085019/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p3_2 : ChartTree 67 6 :=
  .split 0 false
    (.split 1 false
      (.split 1 true
        (.split 0 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p3_2_0)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p3_2_1))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p3_2_2))
      (.split 1 true
        (.split 0 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p3_2_3)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p3_2_4))
        (.split 0 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p3_2_5)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p3_2_6))))
    (.split 1 true
      (.split 0 true
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p3_2_7)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p3_2_8))
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p3_2_9)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p3_2_10)))
      (.split 0 true
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p3_2_11)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p3_2_12))
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p3_2_13)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p3_2_14))))

private theorem support_Hlawka330_advB2Span2Cap64p3_2 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p3_2.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p3_2_0_valid : leaf_Hlawka330_advB2Span2Cap64p3_2_0.Valid model_Hlawka330_advB2Span2Cap64p3_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p3_2_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_2_1_valid : leaf_Hlawka330_advB2Span2Cap64p3_2_1.Valid model_Hlawka330_advB2Span2Cap64p3_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p3_2_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_2_2_valid : leaf_Hlawka330_advB2Span2Cap64p3_2_2.Valid model_Hlawka330_advB2Span2Cap64p3_2 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p3_2_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_2_3_valid : leaf_Hlawka330_advB2Span2Cap64p3_2_3.Valid model_Hlawka330_advB2Span2Cap64p3_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p3_2_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_2_4_valid : leaf_Hlawka330_advB2Span2Cap64p3_2_4.Valid model_Hlawka330_advB2Span2Cap64p3_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p3_2_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_2_5_valid : leaf_Hlawka330_advB2Span2Cap64p3_2_5.Valid model_Hlawka330_advB2Span2Cap64p3_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p3_2_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_2_6_valid : leaf_Hlawka330_advB2Span2Cap64p3_2_6.Valid model_Hlawka330_advB2Span2Cap64p3_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p3_2_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_2_7_valid : leaf_Hlawka330_advB2Span2Cap64p3_2_7.Valid model_Hlawka330_advB2Span2Cap64p3_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p3_2_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_2_8_valid : leaf_Hlawka330_advB2Span2Cap64p3_2_8.Valid model_Hlawka330_advB2Span2Cap64p3_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p3_2_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_2_9_valid : leaf_Hlawka330_advB2Span2Cap64p3_2_9.Valid model_Hlawka330_advB2Span2Cap64p3_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p3_2_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_2_10_valid : leaf_Hlawka330_advB2Span2Cap64p3_2_10.Valid model_Hlawka330_advB2Span2Cap64p3_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p3_2_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_2_11_valid : leaf_Hlawka330_advB2Span2Cap64p3_2_11.Valid model_Hlawka330_advB2Span2Cap64p3_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p3_2_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_2_12_valid : leaf_Hlawka330_advB2Span2Cap64p3_2_12.Valid model_Hlawka330_advB2Span2Cap64p3_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p3_2_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_2_13_valid : leaf_Hlawka330_advB2Span2Cap64p3_2_13.Valid model_Hlawka330_advB2Span2Cap64p3_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p3_2_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p3_2_14_valid : leaf_Hlawka330_advB2Span2Cap64p3_2_14.Valid model_Hlawka330_advB2Span2Cap64p3_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p3_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p3_2_14 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p3_2 : tree_Hlawka330_advB2Span2Cap64p3_2.Valid model_Hlawka330_advB2Span2Cap64p3_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p3_2_0_valid,leaf_Hlawka330_advB2Span2Cap64p3_2_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p3_2_2_valid⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p3_2_3_valid,leaf_Hlawka330_advB2Span2Cap64p3_2_4_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p3_2_5_valid,leaf_Hlawka330_advB2Span2Cap64p3_2_6_valid⟩⟩⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p3_2_7_valid,leaf_Hlawka330_advB2Span2Cap64p3_2_8_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p3_2_9_valid,leaf_Hlawka330_advB2Span2Cap64p3_2_10_valid⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p3_2_11_valid,leaf_Hlawka330_advB2Span2Cap64p3_2_12_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p3_2_13_valid,leaf_Hlawka330_advB2Span2Cap64p3_2_14_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p3_2 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p3_2.orders model_Hlawka330_advB2Span2Cap64p3_2.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p3_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p3_2.orders model_Hlawka330_advB2Span2Cap64p3_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p3_2.orders model_Hlawka330_advB2Span2Cap64p3_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p3_2.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p3_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p3_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p3_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p3_1_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p3_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p3_0_4_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p3_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p3_2.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p3_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p3_2.signs i (model_Hlawka330_advB2Span2Cap64p3_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p3_2 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p3_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p3_2 valid_Hlawka330_advB2Span2Cap64p3_2
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (17/5 : ℝ)≤p) (hb : p≤(69/20 : ℝ))
    (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]]]
    let S : Fin 3 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![false,true,true]],![![true,true,true],![true,true,true],![true,true,false]],![![true,true,true],![true,true,true],![false,true,false]]]
    OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p3_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p3_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p3_2 p ha hb X h

#print axioms solution
