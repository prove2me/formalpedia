-- Prove2me | solution 1 for Hlawka330.advB2Span2Cap64p18
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:31:03.943048+00:00
-- url     : https://prove2.me/submissions/146ee3ac-8004-4a27-8e59-a15947352fef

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
private def cap_Hlawka330_advB2Span2Cap64p18_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5395607/100000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p18_0_0_valid : cap_Hlawka330_advB2Span2Cap64p18_0_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p18_0_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p18_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5395607/100000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p18_0_1_valid : cap_Hlawka330_advB2Span2Cap64p18_0_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p18_0_1) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p18_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(1268841/25000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p18_0_2_valid : cap_Hlawka330_advB2Span2Cap64p18_0_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p18_0_2) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p18_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(19915681/50000000:ℚ),(1268841/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p18_0_3_valid : cap_Hlawka330_advB2Span2Cap64p18_0_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p18_0_3) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p18_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3355939925491/5000000000000:ℚ),(38116687/100000000:ℚ),(38116687/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p18_0_4_valid : cap_Hlawka330_advB2Span2Cap64p18_0_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p18_0_4) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p18_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(19915681/50000000:ℚ),(863841/4000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p18_0_5_valid : cap_Hlawka330_advB2Span2Cap64p18_0_5.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p18_0_5) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p18_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(863841/4000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p18_0_6_valid : cap_Hlawka330_advB2Span2Cap64p18_0_6.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p18_0_6) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p18_0 : ChartReplay 128 57 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 209692878061452051331755901867163791308076044439791423921887091459854323847215512808548976464113607781756295149450093093272790092099164278656160874798538387154216226265551159255267048355825319626642670630862112343818303428033489313914172329138383104078648464866769638966791130387617542083367461771030442608602715417309006820349411026389940383275293569262721659554479184543426946546646242484131890686173620683516537067993057362633912833209293038555745068152755888546173629069929647417046197944028531675316788894886639685769861894799230706326100214844037257805962683332507231606072365332146951360822262538533889460255202559280594491249561533189807886790181868207930759706190097207312234406335352910081874618130183441977439569057382258988465975240300531280572534295986993904669847592517845677754400814423710370652552898370776515066140645811647634861982049764072507198949728750248433237167150844054379955034343443103427597142598960416878747680361532800159655838337237386738508690411372842536310212495370217054334936215708591406875816911496768960629272380277103735489344932568963302815992137631585945656204163123087356168734474456522610847299995938195864181706025742059534071437597419759028167081010502120754696656704201731681659464326173287662344823444084995531624681396567540898435119801328677910056363527585531239572346239931916428345727927217635228838648799672800962544206616711838278736518068825767037033101380874635430380043978221416306151212550157450635770690526627765340067 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p18_0_0,cap_Hlawka330_advB2Span2Cap64p18_0_1,cap_Hlawka330_advB2Span2Cap64p18_0_2,cap_Hlawka330_advB2Span2Cap64p18_0_3,cap_Hlawka330_advB2Span2Cap64p18_0_4,cap_Hlawka330_advB2Span2Cap64p18_0_5,cap_Hlawka330_advB2Span2Cap64p18_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p18_0_0 : ReplayLeaf 57 7 := (decodeReplayLeaf 16 215329774048667463974382981892946538485609792584196897700075563675244151312228039813550879322426970889916990461983318175121044839778450851667005452002086486598736645553423269373268752517299840624043968087664094690098765301406722306601057159995648 (-2707927668816047871/625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_0_1 : ReplayLeaf 57 7 := (decodeReplayLeaf 16 518897825166887095457930866973497818562323101781005993285714010817306581404993127735680941064911265158844957010143888217534341327404283373166488525488991648868861454686162705908076905521907418397215615909820470861327759516314814532696194780745857 (-2141098733725545574797/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_0_2 : ReplayLeaf 57 7 := (decodeReplayLeaf 16 949349569408523842684928420241577762744934151920105770373752640171994256086206043641469941551379595305646601209068745005352368057210344686279899817113286050795069703553378729150541255085383331605181281821889629177730242504659935693919062668263681 (-550029015052690329741/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_0_3 : ReplayLeaf 57 7 := (decodeReplayLeaf 16 889013285451600379809903171111407938580534235125137171610868562292359144978202746554418567785262254465097583785209142238492296446938255882540182005633575815066993253435885152144968416566473266952301222962617143718786945991679473631680654702772483 (-1086567762448334928021/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_0_4 : ReplayLeaf 57 7 := (decodeReplayLeaf 16 1339587534435786325406939019388964660876554643808171717201405316458276917806373542992123267357203188239139061321581483449557755210999289044812760853586517873332653635566695693044891521572391119563339671791874179323757050753213441826150975090868484 (-547615178618362505631/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_0_5 : ReplayLeaf 57 7 := (decodeReplayLeaf 16 1165159908622543181249275109601461393056970261035499207884557771808403840278652785625623582954660640814403897754616424604170774078430918169063351266659154059506536349118188253789939010108599721630202004926010075160811702527216226129976088586928389 (-220465602094056819/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_0_6 : ReplayLeaf 57 7 := (decodeReplayLeaf 16 300588855919597147669905542396315692813502705810564906872361228942836929433912464586770665142496561255002868172618646081688830383259544412508347367822944521452063808197774707811807709002213012908501833003499758244389162711536760259883781907972352 (-1079602391193989580519/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_0_7 : ReplayLeaf 57 7 := (decodeReplayLeaf 16 437711597767878301539492145721957553258507362895442265671201710434493164210959908714809542565737181981731875809005002327544971860521813720253177762007925256616526705025701408632554756908727524247495912124175643210836838517426453405939465014947969 (-213838646349268134639/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_0_8 : ReplayLeaf 57 7 := (decodeReplayLeaf 16 2567420136041318440465691563610213191164764332424425130292112556421750559273490596537978446166614013371525414756966302392372640407399120589128837902864631771151586295804611817968300456403562955574056512703832218287034944497436756731674436962877697 (-1367628740765779833/312500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_0_9 : ReplayLeaf 57 7 := (decodeReplayLeaf 16 985919565251575189223787845437147044982263629734542999346041258085588475524331971673363864638118442644914577099091516630295738475178329625438174658365179475865954697210188657176370940586864193200075676220311314511004566477398939074103356617224451 (-1075268789237726325027/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_0_10 : ReplayLeaf 57 7 := (decodeReplayLeaf 16 1447007944602911871207446901684121700735424610398536766391961568051628405052448138527055911639283498981569516024643536002485820986691850422950357140509264024038375154487518508476537220139041479536146117231466266054637416275145835364885509227262212 (-2164937166277359999969/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_0_11 : ReplayLeaf 57 7 := (decodeReplayLeaf 16 2350466701196824763709269046692494589071226550614722416425354525600717080639809349088074798285438074815545131527428592625372171353317771255180448792668770349357409885850351423514400857576006060036199640637388187496148971688454690457871872185786629 (-1063785088874495788167/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_0_12 : ReplayLeaf 57 7 := (decodeReplayLeaf 16 956182721386342834346461389641214105307559833669680909969454184185824137690546599825844373079992746142059083404377560622278892341499161745623946008526035791302302794749285100787718353124198627569865364008687065026620422136371030082727280356122883 (-8408585259589929063/1953125000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_0_13 : ReplayLeaf 57 7 := (decodeReplayLeaf 16 847313033910389947511448143157239735546555310049250203276153762502340375281259323203938260361113606426784097291777408031026833277355315001400687810489498037784222915325596916077674995566157511460978715523221682475194997259872758599273970078818564 (-2192408787029061981261/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_0_14 : ReplayLeaf 57 7 := (decodeReplayLeaf 16 2507110784611440516911174534093679222861742697045200196120194115660256753554159960991856254271464948597089974229790507398286571149795595058164897569008550427722927825145276665169623404770372972402290046562729059972447229277106147764299552360091909 (-1057123631586597896727/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_0_15 : ReplayLeaf 57 7 := (decodeReplayLeaf 16 1550646236146162680925168229814870126282781380489915484021196331658134328759030188567079305360414382226500775000815746577927580695046440101453471167523579315915297880571689522900742259907618015541499669024103922591966660157499092126726296056164486 (-2206743212967583654071/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p18_0 : ChartTree 57 7 :=
  .split 1 true
    (.split 2 false
      (.split 0 false
        (.split 1 false
          (.split 0 true
            (.leaf leaf_Hlawka330_advB2Span2Cap64p18_0_0)
            (.leaf leaf_Hlawka330_advB2Span2Cap64p18_0_1))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p18_0_2))
        (.split 1 false
          (.split 0 true
            (.leaf leaf_Hlawka330_advB2Span2Cap64p18_0_3)
            (.leaf leaf_Hlawka330_advB2Span2Cap64p18_0_4))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p18_0_5)))
      (.split 0 false
        (.split 1 false
          (.split 0 true
            (.leaf leaf_Hlawka330_advB2Span2Cap64p18_0_6)
            (.leaf leaf_Hlawka330_advB2Span2Cap64p18_0_7))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p18_0_8))
        (.split 2 true
          (.split 1 false
            (.split 0 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p18_0_9)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p18_0_10))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p18_0_11))
          (.split 1 false
            (.split 0 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p18_0_12)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p18_0_13))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p18_0_14)))))
    (.leaf leaf_Hlawka330_advB2Span2Cap64p18_0_15)

private theorem support_Hlawka330_advB2Span2Cap64p18_0 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p18_0.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p18_0_0_valid : leaf_Hlawka330_advB2Span2Cap64p18_0_0.Valid model_Hlawka330_advB2Span2Cap64p18_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p18_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_0_1_valid : leaf_Hlawka330_advB2Span2Cap64p18_0_1.Valid model_Hlawka330_advB2Span2Cap64p18_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p18_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_0_2_valid : leaf_Hlawka330_advB2Span2Cap64p18_0_2.Valid model_Hlawka330_advB2Span2Cap64p18_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p18_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_0_3_valid : leaf_Hlawka330_advB2Span2Cap64p18_0_3.Valid model_Hlawka330_advB2Span2Cap64p18_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p18_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_0_4_valid : leaf_Hlawka330_advB2Span2Cap64p18_0_4.Valid model_Hlawka330_advB2Span2Cap64p18_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p18_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_0_5_valid : leaf_Hlawka330_advB2Span2Cap64p18_0_5.Valid model_Hlawka330_advB2Span2Cap64p18_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p18_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_0_6_valid : leaf_Hlawka330_advB2Span2Cap64p18_0_6.Valid model_Hlawka330_advB2Span2Cap64p18_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 1 false false).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p18_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_0_7_valid : leaf_Hlawka330_advB2Span2Cap64p18_0_7.Valid model_Hlawka330_advB2Span2Cap64p18_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p18_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_0_8_valid : leaf_Hlawka330_advB2Span2Cap64p18_0_8.Valid model_Hlawka330_advB2Span2Cap64p18_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p18_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_0_9_valid : leaf_Hlawka330_advB2Span2Cap64p18_0_9.Valid model_Hlawka330_advB2Span2Cap64p18_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p18_0_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_0_10_valid : leaf_Hlawka330_advB2Span2Cap64p18_0_10.Valid model_Hlawka330_advB2Span2Cap64p18_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p18_0_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_0_11_valid : leaf_Hlawka330_advB2Span2Cap64p18_0_11.Valid model_Hlawka330_advB2Span2Cap64p18_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p18_0_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_0_12_valid : leaf_Hlawka330_advB2Span2Cap64p18_0_12.Valid model_Hlawka330_advB2Span2Cap64p18_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 1 false false).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p18_0_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_0_13_valid : leaf_Hlawka330_advB2Span2Cap64p18_0_13.Valid model_Hlawka330_advB2Span2Cap64p18_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p18_0_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_0_14_valid : leaf_Hlawka330_advB2Span2Cap64p18_0_14.Valid model_Hlawka330_advB2Span2Cap64p18_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p18_0_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_0_15_valid : leaf_Hlawka330_advB2Span2Cap64p18_0_15.Valid model_Hlawka330_advB2Span2Cap64p18_0 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p18_0_15 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p18_0 : tree_Hlawka330_advB2Span2Cap64p18_0.Valid model_Hlawka330_advB2Span2Cap64p18_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p18_0_0_valid,leaf_Hlawka330_advB2Span2Cap64p18_0_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p18_0_2_valid⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p18_0_3_valid,leaf_Hlawka330_advB2Span2Cap64p18_0_4_valid⟩,leaf_Hlawka330_advB2Span2Cap64p18_0_5_valid⟩⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p18_0_6_valid,leaf_Hlawka330_advB2Span2Cap64p18_0_7_valid⟩,leaf_Hlawka330_advB2Span2Cap64p18_0_8_valid⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p18_0_9_valid,leaf_Hlawka330_advB2Span2Cap64p18_0_10_valid⟩,leaf_Hlawka330_advB2Span2Cap64p18_0_11_valid⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p18_0_12_valid,leaf_Hlawka330_advB2Span2Cap64p18_0_13_valid⟩,leaf_Hlawka330_advB2Span2Cap64p18_0_14_valid⟩⟩⟩⟩,leaf_Hlawka330_advB2Span2Cap64p18_0_15_valid⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p18_0 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p18_0.orders model_Hlawka330_advB2Span2Cap64p18_0.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p18_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p18_0.orders model_Hlawka330_advB2Span2Cap64p18_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p18_0.orders model_Hlawka330_advB2Span2Cap64p18_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p18_0.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p18_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p18_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p18_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p18_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p18_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p18_0_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p18_0_6_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p18_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p18_0.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p18_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p18_0.signs i (model_Hlawka330_advB2Span2Cap64p18_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p18_0 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p18_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p18_0 valid_Hlawka330_advB2Span2Cap64p18_0
private def cap_Hlawka330_advB2Span2Cap64p18_1_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p18_1_3_valid : cap_Hlawka330_advB2Span2Cap64p18_1_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p18_1_3) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p18_1 : ChartReplay 128 9 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 39792204999584292978084418884425042386714848817462330189798665077500134959401027313347684402409730056978408836476766294353918296160932010122432467237458775621701375400656786538629807971900675201659442957011384254941189382797075582983 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p18_0_0,cap_Hlawka330_advB2Span2Cap64p18_0_1,cap_Hlawka330_advB2Span2Cap64p18_0_2,cap_Hlawka330_advB2Span2Cap64p18_1_3,cap_Hlawka330_advB2Span2Cap64p18_0_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p18_1_0 : ReplayLeaf 9 5 := (decodeReplayLeaf 16 1408799206072186882092531998023760664003016618165666762838199572711751074545264108001042505003324143933324946480944025407087558674182273440146840104480801352209789328048606838886767920634229273470811232449900433529966209753230353137518748954616064 (-219462773125200213099/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_1_1 : ReplayLeaf 9 5 := (decodeReplayLeaf 16 1148697935428195275096069788232274785021163038952221625990150781676212000644614625436016903075668557143387883047050506509858856390383314374740836375862060807769684132767224728811660470859849664181256319009614010108956304096991128420210427683315842 (-1050767152517381070123/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_1_2 : ReplayLeaf 9 5 := (decodeReplayLeaf 16 1253780998161144503197250116815031672278478230542051056929287135708355991929338270829739131185716918793271466572224959842923198858366044756581454029427273400729847279707564705676879428612117667399961879400519456011092223918903400734445120834420996 (-10880829148227153111/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_1_3 : ReplayLeaf 9 5 := (decodeReplayLeaf 16 1443471005744102347248907318667847860091568092465720254639698071649785955707006365219597225289205264548517085225543292161227140623810617082963851633035256592065899731577348653443541705779042883008052708453591505405015988229483018666159131643253252 (-1102050734843557667457/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p18_1 : ChartTree 9 5 :=
  .split 1 false
    (.split 0 false
      (.split 0 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p18_1_0)
        (.leaf leaf_Hlawka330_advB2Span2Cap64p18_1_1))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p18_1_2))
    (.leaf leaf_Hlawka330_advB2Span2Cap64p18_1_3)

private theorem support_Hlawka330_advB2Span2Cap64p18_1 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p18_1.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p18_1_0_valid : leaf_Hlawka330_advB2Span2Cap64p18_1_0.Valid model_Hlawka330_advB2Span2Cap64p18_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p18_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_1_1_valid : leaf_Hlawka330_advB2Span2Cap64p18_1_1.Valid model_Hlawka330_advB2Span2Cap64p18_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p18_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_1_2_valid : leaf_Hlawka330_advB2Span2Cap64p18_1_2.Valid model_Hlawka330_advB2Span2Cap64p18_1 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p18_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_1_3_valid : leaf_Hlawka330_advB2Span2Cap64p18_1_3.Valid model_Hlawka330_advB2Span2Cap64p18_1 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_1) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p18_1_3 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p18_1 : tree_Hlawka330_advB2Span2Cap64p18_1.Valid model_Hlawka330_advB2Span2Cap64p18_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p18_1_0_valid,leaf_Hlawka330_advB2Span2Cap64p18_1_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p18_1_2_valid⟩,leaf_Hlawka330_advB2Span2Cap64p18_1_3_valid⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p18_1 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p18_1.orders model_Hlawka330_advB2Span2Cap64p18_1.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p18_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p18_1.orders model_Hlawka330_advB2Span2Cap64p18_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p18_1.orders model_Hlawka330_advB2Span2Cap64p18_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p18_1.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p18_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p18_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p18_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p18_1_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p18_0_5_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p18_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p18_1.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p18_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p18_1.signs i (model_Hlawka330_advB2Span2Cap64p18_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p18_1 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p18_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p18_1 valid_Hlawka330_advB2Span2Cap64p18_1
private def cap_Hlawka330_advB2Span2Cap64p18_2_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p18_2_3_valid : cap_Hlawka330_advB2Span2Cap64p18_2_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p18_2_3) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p18_2 : ChartReplay 128 64 9 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 4004197859593966755718845826186032109083920061668871656973626150633407644295171707138268574684931228062534595698482247913174382450467347685100908137837391483739489867771503234765218704347122247886985750403212946153853049669175985677976240971503169942061518768973875680971505690980220801640646472964212777272578391054937163182766280627713820659069349643163673277677994913415600906134808613239699453673403744725698721094165752544403549857823588609606637319061363248513057862029039938289581400626944555582993550891300369253726224690469212806353049175494014594848891999425928440658512162975697704537606892671595028992366892998785676087439049780030751285288273918346999738250334050434720565210063106916259987092008945150579360927651974150044402818160757162819695250884409550880875617719748375310357131387478600824465887547954056018410344757547038509372274736363123141041222980765828925860101140471709598792650887408030077401794311506231285229434237691185174752315791271269771829911584030754232754194326100570935079945002028471541043192707430928410596577367102937698798223227878688042451571184748893977356069925875978274547242406220141209516560890230072863744694941692963182520709932379826219376435099651773019721846197587129811686673047123570670092585391090783061966574685101946991898246913634669858086802086230341168146969728397682681934276462082456292842319930954999028827891242315736406010052319554743022916847017617889224893879169355949127601564983362263784265307528754355773331387895032107066273713019973922661535835460679323954312021691963750742079493596243395792630251532136094729243901361533646206792532768121889967255296793170070344007311674320361487610 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p18_0_0,cap_Hlawka330_advB2Span2Cap64p18_0_1,cap_Hlawka330_advB2Span2Cap64p18_0_2,cap_Hlawka330_advB2Span2Cap64p18_2_3,cap_Hlawka330_advB2Span2Cap64p18_0_3,cap_Hlawka330_advB2Span2Cap64p18_0_4,cap_Hlawka330_advB2Span2Cap64p18_0_6,cap_Hlawka330_advB2Span2Cap64p18_0_5,cap_Hlawka330_advB2Span2Cap64p18_1_3]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p18_2_0 : ReplayLeaf 64 9 := (decodeReplayLeaf 16 2961937611894058107887634938273340995546456246429682339591928503277697315476718905596911813351961610584354898192038231620083697066668597759447065418302378648639483842752650453997047033184308124230262705298816974478101740318306113094465637830455430 (-110145397486467591/25000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_2_1 : ReplayLeaf 64 9 := (decodeReplayLeaf 16 2464168068396547028053771317674073466288503693495633026935433037571577318982609822296233944435243700840172053583476247463440458659280687337178607120040581386620288195984976811564593187766551580065342081681417248742238833009666759122882886321385605 (-10725122934644642607/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_2_2 : ReplayLeaf 64 9 := (decodeReplayLeaf 16 1909598450486843375428956527641958015458183168200171991789663904270733830524621341108394275046646428798057976296687822306356932229407213386947664587414771732501736722090551223858585104148556882982571419339529379420354318331938008930819038513258626 (-275329661390670262977/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_2_3 : ReplayLeaf 64 9 := (decodeReplayLeaf 16 1940902590306978390367591011487732799222685419195432816577633698286585851536547743148725833080582121645036417045157700365134409635532543231589700842111662226531025393684612161294467907513864279036679752551498141454488151542704535726825973711646850 (-1378330765675947/312500000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_2_4 : ReplayLeaf 64 9 := (decodeReplayLeaf 16 2137437002142110853533464836787588286603033474460286840868413462222718971452741584190082235331446641744398756029277378541304031002229440730544826850381004499870285273047450417250619395189814930328461200366753358000230500873033782360178091786002561 (-10822519841881947/2500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_2_5 : ReplayLeaf 64 9 := (decodeReplayLeaf 16 3255971079593475364465926654897060091887176566883957253089720787585959243402486147726262491546651828125569094652126289723793638628155410732423007956474560584541949009666442421196777594293102627681745789945220133608913710103961015274831371023818887 (-10813075517105423241/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_2_6 : ReplayLeaf 64 9 := (decodeReplayLeaf 16 3715993097574179315394800517983494646390854064327759285173372463609743767860662357309730659756394165213143749422589522023035594252345776646383264565975348544276728736063130790120794237587834744043987817327671004618901762326101120428105300975583362 (-42799588627644663/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_2_7 : ReplayLeaf 64 9 := (decodeReplayLeaf 16 2810529091921165574487334348215353606271012623049298473333258043570896405072090622215626096686408127897227512560238855958925539430959973848155587609602845001983227088307354124977213407091190672799706780523730081252678483140764048786192322188665096 (-212465366315201704839/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_2_8 : ReplayLeaf 64 9 := (decodeReplayLeaf 16 2768570376679886151781930970711215607713104845486248916140073310841033444192410558537114380527443111086912304633097903751812182709170204323541682545825559046837100744215777058591743541666957713032067145728964944440496374759096779752171526866534916 (-220028598031613109/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_2_9 : ReplayLeaf 64 9 := (decodeReplayLeaf 16 2319355334715821444456300559059836289105380583931273818634476279327959876711451344922601693854568334448005048453218436674784477515739691039586986251706226202005364671205974094314584417744528226387532768867280795826376908174392030480883966885105797 (-544930726308976589451/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_2_10 : ReplayLeaf 64 9 := (decodeReplayLeaf 16 1438199705912528266961379078046623865665850792606366520628305123435243560893814137045514733265220503491465553946894829187600450393263480898630498940836647944867017984679071154215753252297031668298239729811654741945886588371895062256397880734617730 (-544291859859876149553/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p18_2 : ChartTree 64 9 :=
  .split 1 false
    (.split 2 false
      (.split 1 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p18_2_0)
        (.leaf leaf_Hlawka330_advB2Span2Cap64p18_2_1))
      (.split 0 true
        (.split 2 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p18_2_2)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p18_2_3))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p18_2_4)))
    (.split 2 false
      (.split 1 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p18_2_5)
        (.split 2 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p18_2_6)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p18_2_7)))
      (.split 1 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p18_2_8)
        (.split 2 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p18_2_9)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p18_2_10))))

private theorem support_Hlawka330_advB2Span2Cap64p18_2 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p18_2.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p18_2_0_valid : leaf_Hlawka330_advB2Span2Cap64p18_2_0.Valid model_Hlawka330_advB2Span2Cap64p18_2 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p18_2_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_2_1_valid : leaf_Hlawka330_advB2Span2Cap64p18_2_1.Valid model_Hlawka330_advB2Span2Cap64p18_2 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p18_2_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_2_2_valid : leaf_Hlawka330_advB2Span2Cap64p18_2_2.Valid model_Hlawka330_advB2Span2Cap64p18_2 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 true false).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p18_2_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_2_3_valid : leaf_Hlawka330_advB2Span2Cap64p18_2_3.Valid model_Hlawka330_advB2Span2Cap64p18_2 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 true false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p18_2_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_2_4_valid : leaf_Hlawka330_advB2Span2Cap64p18_2_4.Valid model_Hlawka330_advB2Span2Cap64p18_2 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p18_2_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_2_5_valid : leaf_Hlawka330_advB2Span2Cap64p18_2_5.Valid model_Hlawka330_advB2Span2Cap64p18_2 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p18_2_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_2_6_valid : leaf_Hlawka330_advB2Span2Cap64p18_2_6.Valid model_Hlawka330_advB2Span2Cap64p18_2 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p18_2_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_2_7_valid : leaf_Hlawka330_advB2Span2Cap64p18_2_7.Valid model_Hlawka330_advB2Span2Cap64p18_2 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p18_2_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_2_8_valid : leaf_Hlawka330_advB2Span2Cap64p18_2_8.Valid model_Hlawka330_advB2Span2Cap64p18_2 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p18_2_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_2_9_valid : leaf_Hlawka330_advB2Span2Cap64p18_2_9.Valid model_Hlawka330_advB2Span2Cap64p18_2 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p18_2_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_2_10_valid : leaf_Hlawka330_advB2Span2Cap64p18_2_10.Valid model_Hlawka330_advB2Span2Cap64p18_2 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p18_2_10 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p18_2 : tree_Hlawka330_advB2Span2Cap64p18_2.Valid model_Hlawka330_advB2Span2Cap64p18_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p18_2_0_valid,leaf_Hlawka330_advB2Span2Cap64p18_2_1_valid⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p18_2_2_valid,leaf_Hlawka330_advB2Span2Cap64p18_2_3_valid⟩,leaf_Hlawka330_advB2Span2Cap64p18_2_4_valid⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p18_2_5_valid,⟨leaf_Hlawka330_advB2Span2Cap64p18_2_6_valid,leaf_Hlawka330_advB2Span2Cap64p18_2_7_valid⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p18_2_8_valid,⟨leaf_Hlawka330_advB2Span2Cap64p18_2_9_valid,leaf_Hlawka330_advB2Span2Cap64p18_2_10_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p18_2 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p18_2.orders model_Hlawka330_advB2Span2Cap64p18_2.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p18_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p18_2.orders model_Hlawka330_advB2Span2Cap64p18_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p18_2.orders model_Hlawka330_advB2Span2Cap64p18_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p18_2.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p18_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p18_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p18_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p18_2_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p18_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p18_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p18_0_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p18_0_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p18_1_3_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p18_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p18_2.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p18_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p18_2.signs i (model_Hlawka330_advB2Span2Cap64p18_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p18_2 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p18_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p18_2 valid_Hlawka330_advB2Span2Cap64p18_2

private def model_Hlawka330_advB2Span2Cap64p18_3 : ChartReplay 128 7 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 11870082044147205278255286295323982925223566983044332955115650125497641738813363445580457056253941496477345468302593296500079713889601192925041562018904534297023384876657346571920300 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p18_3_0 : ReplayLeaf 7 0 := (decodeReplayLeaf 16 3745253178407459767167357497375653055764407144856566175486915812047199220122311092049226700401352823151611184547886762394640746523234527560996784070082555509015846928713768051997785520382515440833493988555396607853758173383014782075040433644032000 (-220326503042879511/50000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p18_3 : ChartTree 7 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p18_3_0

private theorem support_Hlawka330_advB2Span2Cap64p18_3 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p18_3.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p18_3_0_valid : leaf_Hlawka330_advB2Span2Cap64p18_3_0.Valid model_Hlawka330_advB2Span2Cap64p18_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_3) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p18_3_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p18_3 : tree_Hlawka330_advB2Span2Cap64p18_3.Valid model_Hlawka330_advB2Span2Cap64p18_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p18_3_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p18_3 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p18_3.orders model_Hlawka330_advB2Span2Cap64p18_3.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p18_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p18_3.orders model_Hlawka330_advB2Span2Cap64p18_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p18_3.orders model_Hlawka330_advB2Span2Cap64p18_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p18_3.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p18_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p18_3.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p18_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p18_3.signs i (model_Hlawka330_advB2Span2Cap64p18_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p18_3 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p18_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p18_3 valid_Hlawka330_advB2Span2Cap64p18_3
private def model_Hlawka330_advB2Span2Cap64p18_4 : ChartReplay 128 30 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 84868661576423767101069781444378128642044896567155934998170213651086637004494251587570124000622919234890969617462037130957235288330041394365748114474152260378049699437905601688339473629828120882631279478323865888540855543568504848961254929148316631064653182236271994057188708173869315384203907192167134609328985242826627322353399419024260323401495899071545370641779425049896067514464706974441021135182522207647172961538621256621592488134602610822473352491762834450132706841140053679167508872362240061486388426262177214433308594980431686089531344908144797933774439931639737388589041244007118251269200920022235879215607152487689287618822166851067760382285428794849566674110891620937019860743321167578643192655209220591344091439101722038585677045410241615601651089567521123756781 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p18_0_0,cap_Hlawka330_advB2Span2Cap64p18_2_3,cap_Hlawka330_advB2Span2Cap64p18_0_3,cap_Hlawka330_advB2Span2Cap64p18_0_6,cap_Hlawka330_advB2Span2Cap64p18_0_2,cap_Hlawka330_advB2Span2Cap64p18_1_3,cap_Hlawka330_advB2Span2Cap64p18_0_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p18_4_0 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 462095953516429235197157765357675072507509708470465188071185077223968456916990639027813332740620194055616449679908002970188672448486887644899397547540954060314080354679118859377797409488291308016299355071367795719046390309489383235451335160037632 (-10725854170214103/2500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_4_1 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 3281498348643980756517127822500736309745277831872067856829883326204987151998286130503777335377125288329420812018186210640297230056981265569424762749355673363188633030016449843162337241686669477925494016075210325298059824402621325208419909071609989 (-108528807553033983/25000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_4_2 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 1718574266984819493365898300550309666048440040224360190681331311743593265864308689388649387801910368762377681961318478829094289103962080346854246295504508382565319471007313045810911445383401732649276375159672992744489696887413635452985729840812288 (-27337176752462857341/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_4_3 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 1724454960822923224012578610471367710461413369909891094121625852681642304181733571694498963979198022532648780975529950460278894373130081093698255529629259154459952480325943765231635591571639281841393452997195092193863059769553416356183839982874753 (-107177926460159482743/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_4_4 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 2922468280025410724617180782976971250337383243551987740189046413266330020456908173748725733427149046558314562115831170454271897175975613280714537899967682420134702428100854737497592030396099156760032784785902928120921838988967133667342839405867523 (-2159108759960612036613/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_4_5 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 2363283510532486653441324711767014585463840478166493785738169758871294193026440783775692641196757511505236723796308350787687234099747021280135701835553240730162399800009824805456100142088129421738858455144055862717385338327135279043792722110505090 (-108155134759148955093/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_4_6 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 2011016553693259002774955750235501713061159315261188104588214364197765361426760030223532167815430517554739407130784326113167174890035381430778057350189143305580826450535567606098470594825243910335518037208328610193971195594350483002892771494777094 (-549294778355990206593/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p18_4 : ChartTree 30 7 :=
  .split 0 false
    (.split 1 true
      (.split 0 true
        (.split 2 true
          (.split 1 false
            (.leaf leaf_Hlawka330_advB2Span2Cap64p18_4_0)
            (.leaf leaf_Hlawka330_advB2Span2Cap64p18_4_1))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p18_4_2))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p18_4_3))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p18_4_4))
    (.split 0 true
      (.leaf leaf_Hlawka330_advB2Span2Cap64p18_4_5)
      (.leaf leaf_Hlawka330_advB2Span2Cap64p18_4_6))

private theorem support_Hlawka330_advB2Span2Cap64p18_4 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p18_4.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p18_4_0_valid : leaf_Hlawka330_advB2Span2Cap64p18_4_0.Valid model_Hlawka330_advB2Span2Cap64p18_4 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_4) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p18_4_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_4_1_valid : leaf_Hlawka330_advB2Span2Cap64p18_4_1.Valid model_Hlawka330_advB2Span2Cap64p18_4 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_4) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p18_4_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_4_2_valid : leaf_Hlawka330_advB2Span2Cap64p18_4_2.Valid model_Hlawka330_advB2Span2Cap64p18_4 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p18_4_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_4_3_valid : leaf_Hlawka330_advB2Span2Cap64p18_4_3.Valid model_Hlawka330_advB2Span2Cap64p18_4 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p18_4_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_4_4_valid : leaf_Hlawka330_advB2Span2Cap64p18_4_4.Valid model_Hlawka330_advB2Span2Cap64p18_4 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_4) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p18_4_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_4_5_valid : leaf_Hlawka330_advB2Span2Cap64p18_4_5.Valid model_Hlawka330_advB2Span2Cap64p18_4 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_4) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p18_4_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_4_6_valid : leaf_Hlawka330_advB2Span2Cap64p18_4_6.Valid model_Hlawka330_advB2Span2Cap64p18_4 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_4) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p18_4_6 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p18_4 : tree_Hlawka330_advB2Span2Cap64p18_4.Valid model_Hlawka330_advB2Span2Cap64p18_4 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p18_4_0_valid,leaf_Hlawka330_advB2Span2Cap64p18_4_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p18_4_2_valid⟩,leaf_Hlawka330_advB2Span2Cap64p18_4_3_valid⟩,leaf_Hlawka330_advB2Span2Cap64p18_4_4_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p18_4_5_valid,leaf_Hlawka330_advB2Span2Cap64p18_4_6_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p18_4 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p18_4.orders model_Hlawka330_advB2Span2Cap64p18_4.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p18_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p18_4.orders model_Hlawka330_advB2Span2Cap64p18_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p18_4.orders model_Hlawka330_advB2Span2Cap64p18_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p18_4.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p18_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p18_2_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p18_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p18_0_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p18_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p18_1_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p18_0_4_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p18_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p18_4.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p18_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p18_4.signs i (model_Hlawka330_advB2Span2Cap64p18_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p18_4 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p18_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p18_4 valid_Hlawka330_advB2Span2Cap64p18_4

private def model_Hlawka330_advB2Span2Cap64p18_5 : ChartReplay 128 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 14262394663592809227899613817611953600991438819549247266890248190162466056138548999944106536239124413068 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p18_5_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 2577751000199291994103044664800728586478843672488491404981221825313602163241204731587483143710281413937985281497078895602451749634262174499672089891757567507041327355821591359961083415914879314894326138301225808086023554523613979770023769216909312 (-441016473733421171877/100000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p18_5 : ChartTree 4 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p18_5_0

private theorem support_Hlawka330_advB2Span2Cap64p18_5 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p18_5.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p18_5_0_valid : leaf_Hlawka330_advB2Span2Cap64p18_5_0.Valid model_Hlawka330_advB2Span2Cap64p18_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_5) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p18_5_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p18_5 : tree_Hlawka330_advB2Span2Cap64p18_5.Valid model_Hlawka330_advB2Span2Cap64p18_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p18_5_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p18_5 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p18_5.orders model_Hlawka330_advB2Span2Cap64p18_5.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p18_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p18_5.orders model_Hlawka330_advB2Span2Cap64p18_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p18_5.orders model_Hlawka330_advB2Span2Cap64p18_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p18_5.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p18_5.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p18_5.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p18_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p18_5.signs i (model_Hlawka330_advB2Span2Cap64p18_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p18_5 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p18_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p18_5 valid_Hlawka330_advB2Span2Cap64p18_5
private def model_Hlawka330_advB2Span2Cap64p18_6 : ChartReplay 128 62 9 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 678090635047432884507359475806741982899745201069870533523336104185773846689416983366772218820248165106272095681280420161591500042742952969008359595095552243192065035177334602180631159951265666034261423429178515804793122424548031740311410918992090601836524882591463924906442462302435028932242302063052524774382647743503626280375690623200297476814109088413164274825122433229181871112253492206182085236368106346184808291951915055101112587363415145892115615717743119466908548813261659025609322297852749554071247957716241551979700145865280692728055643946126530656687112801417907217125761088649266488200460117998020135895255161394919019233275772035071050896598555635759701499844559445710366988162220037561528994090252229131365699893435440534345297664877573576128964233507520204578967055908489462021974827716913678155919388730069409035294568035322246213262932572216527208338314919443502406051216981651545769171285980224638759883391740289110962664750337623992948591533414798856875943931305586765487256027244652524889845547789902970778182962534354206769637323682165285698089056324316100569173670699501366725771145348730830604499686165637851066788112778091203101444135181751169738309487542466094871686797076401886672360958555509352852494253554852383934516390678073456691530674713784208955212059749780645208906893421239362078102242583961402760298716077458979289953304548250589072501243596681125319310136051669754476217096602041193719157255715306459703456614633303418332559156292772051123465012419371985013586989563810127119243151546631036093910632614603826517226019839256583220001570145667740428611955805136380251570 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p18_0_0,cap_Hlawka330_advB2Span2Cap64p18_0_1,cap_Hlawka330_advB2Span2Cap64p18_0_2,cap_Hlawka330_advB2Span2Cap64p18_2_3,cap_Hlawka330_advB2Span2Cap64p18_0_3,cap_Hlawka330_advB2Span2Cap64p18_0_4,cap_Hlawka330_advB2Span2Cap64p18_0_6,cap_Hlawka330_advB2Span2Cap64p18_0_5,cap_Hlawka330_advB2Span2Cap64p18_1_3]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p18_6_0 : ReplayLeaf 62 9 := (decodeReplayLeaf 16 2391415759237081672501487401687988781477138768101002088696309710637041501424588531469257171977744584449257355158242786365712590148522268945155798143821674868117890751385746498756531445712712578504595365827346076821458328563653253383026582515810816 (-2752911279698499801/625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_6_1 : ReplayLeaf 62 9 := (decodeReplayLeaf 16 2462450663976110003933957297317055742676792128843443023797706674328792195109399741369206349984199255739497301119485808818477616529310376320218810250325734306321153710460474740780569980941875959549510119266507611036219106456346997649900389795266693 (-10731039819948444081/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_6_2 : ReplayLeaf 62 9 := (decodeReplayLeaf 16 2836087408913873851033304338787761357354351419660927760303451130026423840851639179719659873038339813435873221855481678510959543402614555038919776883712907212352230774673238451258522487252351585793557827050800058260526317015679868998605786988683394 (-135232503011268040959/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_6_3 : ReplayLeaf 62 9 := (decodeReplayLeaf 16 2771207263824914221453721971041646848853176541087539508773747776811592940782183893114244548103480690983223901330120308267641930327027963726580588900649156698223883941298942532750982627436484094717731360232366244306394743425659162596379545945407618 (-1060886467084934862741/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_6_4 : ReplayLeaf 62 9 := (decodeReplayLeaf 16 2011483653313668150940624933374811675240631159872702640348335763847251206859525245055535812080942600717572898907825987714335689512557280828447513826895319910474678499596511924833158334630134451510336019727755012869161210877508639914318081870270594 (-1081244145925763470911/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_6_5 : ReplayLeaf 62 9 := (decodeReplayLeaf 16 2473581924288410069966239905660648841873129352942782904098156738506374687731082768184875905621833151836939642708662647230475152753865974268072379470304860469046561853196162355721697852127184670625214386221112680571322686542495161305636490490871938 (-212149578888432381/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_6_6 : ReplayLeaf 62 9 := (decodeReplayLeaf 16 2641632167329093966773332875724164528947085668118032709279540905368756655582571154407208865132988726342061094050971816699532159786884031248175807202423975360513534027585269568058571812193587231842226002421377787536047083312510924365119651637551234 (-135012881940282465129/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_6_7 : ReplayLeaf 62 9 := (decodeReplayLeaf 16 3373216730886654703287557207066707943721825309286069305944082287057586334632891450070385239740178327733533005241575434348410890952318267362953462194573838253982965266517856350330586011569940646363175646798285641975954391607509434482337058839953672 (-270687925176126061659/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_6_8 : ReplayLeaf 62 9 := (decodeReplayLeaf 16 3511121401614916558178897914913868948912926260399340910714196957377988195771795368406483485685578769218103485748699928579658963300303936337392730953487436619304486783326947058236958990054427450608624709441523390559780840586504689075060425368760584 (-2133344526839877308277/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_6_9 : ReplayLeaf 62 9 := (decodeReplayLeaf 16 2840159299649333783777480385742668238868624904331750731403098051291592158453844601227983410978007352625267095436132160565590333064836010236487660640859074928214858652093907956084103984599129817921155694621876716875996034646599920183564952142180482 (-21249294549324243/5000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_6_10 : ReplayLeaf 62 9 := (decodeReplayLeaf 16 2717741561286200440612944341885701172253128816911250017044859436044118369407553617581032321365109808671972955040334876860125793522201997915429241865643760100956600829638149721002777540347931015921402539648735385398450227431412204986486718145937536 (-21995243768379831/5000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_6_11 : ReplayLeaf 62 9 := (decodeReplayLeaf 16 2836993034670971286383072066601314333224580780679938548753781431719573559955554763979338425879438687138705771010279848105796936493848858620729259817694925471525922970276132230521249353932475741295618601658190830064165566278586195157434839808712834 (-275373180268173801693/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_6_12 : ReplayLeaf 62 9 := (decodeReplayLeaf 16 1119292252248507942711115212754654592516204098051688125190459334685337835628195124289623880442971585305895500225579096877346966480899303940884716590666620929446452931780924870622425927355170080300984449941915848424698066981852556280423051412918402 (-5499313645104168669/1250000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p18_6 : ChartTree 62 9 :=
  .split 1 false
    (.split 2 false
      (.split 1 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p18_6_0)
        (.leaf leaf_Hlawka330_advB2Span2Cap64p18_6_1))
      (.split 0 true
        (.split 2 true
          (.split 1 true
            (.leaf leaf_Hlawka330_advB2Span2Cap64p18_6_2)
            (.leaf leaf_Hlawka330_advB2Span2Cap64p18_6_3))
          (.split 1 true
            (.leaf leaf_Hlawka330_advB2Span2Cap64p18_6_4)
            (.leaf leaf_Hlawka330_advB2Span2Cap64p18_6_5)))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p18_6_6)))
    (.split 2 false
      (.split 1 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p18_6_7)
        (.split 2 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p18_6_8)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p18_6_9)))
      (.split 1 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p18_6_10)
        (.split 2 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p18_6_11)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p18_6_12))))

private theorem support_Hlawka330_advB2Span2Cap64p18_6 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p18_6.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p18_6_0_valid : leaf_Hlawka330_advB2Span2Cap64p18_6_0.Valid model_Hlawka330_advB2Span2Cap64p18_6 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_6) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p18_6_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_6_1_valid : leaf_Hlawka330_advB2Span2Cap64p18_6_1.Valid model_Hlawka330_advB2Span2Cap64p18_6 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_6) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p18_6_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_6_2_valid : leaf_Hlawka330_advB2Span2Cap64p18_6_2.Valid model_Hlawka330_advB2Span2Cap64p18_6 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_6) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p18_6_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_6_3_valid : leaf_Hlawka330_advB2Span2Cap64p18_6_3.Valid model_Hlawka330_advB2Span2Cap64p18_6 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_6) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p18_6_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_6_4_valid : leaf_Hlawka330_advB2Span2Cap64p18_6_4.Valid model_Hlawka330_advB2Span2Cap64p18_6 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_6) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p18_6_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_6_5_valid : leaf_Hlawka330_advB2Span2Cap64p18_6_5.Valid model_Hlawka330_advB2Span2Cap64p18_6 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_6) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p18_6_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_6_6_valid : leaf_Hlawka330_advB2Span2Cap64p18_6_6.Valid model_Hlawka330_advB2Span2Cap64p18_6 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_6) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p18_6_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_6_7_valid : leaf_Hlawka330_advB2Span2Cap64p18_6_7.Valid model_Hlawka330_advB2Span2Cap64p18_6 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_6) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p18_6_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_6_8_valid : leaf_Hlawka330_advB2Span2Cap64p18_6_8.Valid model_Hlawka330_advB2Span2Cap64p18_6 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p18_6_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_6_9_valid : leaf_Hlawka330_advB2Span2Cap64p18_6_9.Valid model_Hlawka330_advB2Span2Cap64p18_6 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p18_6_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_6_10_valid : leaf_Hlawka330_advB2Span2Cap64p18_6_10.Valid model_Hlawka330_advB2Span2Cap64p18_6 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_6) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p18_6_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_6_11_valid : leaf_Hlawka330_advB2Span2Cap64p18_6_11.Valid model_Hlawka330_advB2Span2Cap64p18_6 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p18_6_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_6_12_valid : leaf_Hlawka330_advB2Span2Cap64p18_6_12.Valid model_Hlawka330_advB2Span2Cap64p18_6 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p18_6_12 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p18_6 : tree_Hlawka330_advB2Span2Cap64p18_6.Valid model_Hlawka330_advB2Span2Cap64p18_6 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p18_6_0_valid,leaf_Hlawka330_advB2Span2Cap64p18_6_1_valid⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p18_6_2_valid,leaf_Hlawka330_advB2Span2Cap64p18_6_3_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p18_6_4_valid,leaf_Hlawka330_advB2Span2Cap64p18_6_5_valid⟩⟩,leaf_Hlawka330_advB2Span2Cap64p18_6_6_valid⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p18_6_7_valid,⟨leaf_Hlawka330_advB2Span2Cap64p18_6_8_valid,leaf_Hlawka330_advB2Span2Cap64p18_6_9_valid⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p18_6_10_valid,⟨leaf_Hlawka330_advB2Span2Cap64p18_6_11_valid,leaf_Hlawka330_advB2Span2Cap64p18_6_12_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p18_6 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p18_6.orders model_Hlawka330_advB2Span2Cap64p18_6.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p18_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p18_6.orders model_Hlawka330_advB2Span2Cap64p18_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p18_6.orders model_Hlawka330_advB2Span2Cap64p18_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p18_6.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p18_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p18_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p18_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p18_2_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p18_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p18_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p18_0_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p18_0_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p18_1_3_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p18_6.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p18_6.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p18_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p18_6.signs i (model_Hlawka330_advB2Span2Cap64p18_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p18_6 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p18_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p18_6 valid_Hlawka330_advB2Span2Cap64p18_6
private def model_Hlawka330_advB2Span2Cap64p18_7 : ChartReplay 128 10 4 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 4829480957319226721848194453888877160563558071250991050211750947982102904367547145972878874249512609440066298785245780560462787060670070711232817026952072137095590894720337993418432376639726194858137062703763760687770066738768514691978400964353003564846458090 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p18_0_0,cap_Hlawka330_advB2Span2Cap64p18_1_3,cap_Hlawka330_advB2Span2Cap64p18_0_2,cap_Hlawka330_advB2Span2Cap64p18_0_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p18_7_0 : ReplayLeaf 10 4 := (decodeReplayLeaf 16 3654766868112848886757565223164255859514042220735682040396016783895958675794048556851495495660387393879783125053681391790092397662348264751548404808309736722635762290219093836967217954532746291561450627109346381043539267050740516725036972323053702 (-10893530337164821911/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_7_1 : ReplayLeaf 10 4 := (decodeReplayLeaf 16 2213543504889834464296462580746616011974496053427596555842412331516151322471233224699732307756457631409193791087753263272010027018527577362002286398597851190085475018461648245088664599403619834616721175405781295685721765660700347407497023049093253 (-2092814793785955471303/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_7_2 : ReplayLeaf 10 4 := (decodeReplayLeaf 16 2784460176932644942217490622745315174084453835705878533511332347676714968904311348547017833901078798171028368539793675700703635102002414055299099760365274417741291977726953876062934451399537918784556857751479267853782284567766163326294382640013827 (-1095678069598934783559/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p18_7 : ChartTree 10 4 :=
  .split 1 false
    (.split 1 true
      (.leaf leaf_Hlawka330_advB2Span2Cap64p18_7_0)
      (.leaf leaf_Hlawka330_advB2Span2Cap64p18_7_1))
    (.leaf leaf_Hlawka330_advB2Span2Cap64p18_7_2)

private theorem support_Hlawka330_advB2Span2Cap64p18_7 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p18_7.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p18_7_0_valid : leaf_Hlawka330_advB2Span2Cap64p18_7_0.Valid model_Hlawka330_advB2Span2Cap64p18_7 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_7) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p18_7_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_7_1_valid : leaf_Hlawka330_advB2Span2Cap64p18_7_1.Valid model_Hlawka330_advB2Span2Cap64p18_7 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_7) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p18_7_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_7_2_valid : leaf_Hlawka330_advB2Span2Cap64p18_7_2.Valid model_Hlawka330_advB2Span2Cap64p18_7 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_7) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p18_7_2 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p18_7 : tree_Hlawka330_advB2Span2Cap64p18_7.Valid model_Hlawka330_advB2Span2Cap64p18_7 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_Hlawka330_advB2Span2Cap64p18_7_0_valid,leaf_Hlawka330_advB2Span2Cap64p18_7_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p18_7_2_valid⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p18_7 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p18_7.orders model_Hlawka330_advB2Span2Cap64p18_7.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p18_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p18_7.orders model_Hlawka330_advB2Span2Cap64p18_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p18_7.orders model_Hlawka330_advB2Span2Cap64p18_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p18_7.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p18_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p18_1_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p18_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p18_0_5_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p18_7.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p18_7.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p18_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p18_7.signs i (model_Hlawka330_advB2Span2Cap64p18_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p18_7 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p18_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p18_7 valid_Hlawka330_advB2Span2Cap64p18_7
private def model_Hlawka330_advB2Span2Cap64p18_8 : ChartReplay 128 32 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 1451519805935593031106174571293404630874016579736930476741285201378739054178407359093863270712839650895984387950006310470472657655752830385200346493196999812704472486392788460712307252593949394868951176200874924379166143362672554013929135482446152320526811630272394165447163635440369896781416361544117758714357643347322892707789673826064678676080538820565086365726830469065412377008649960153314409130709947926302256179517179300038177416438155609130035977630411416570898353186895149897924921277001450231226814951202643869066502689638549670572551395906052593256184532507416702981122305958981778537198743806844808802385146908825046522115541172998267140550608147844725339847522562205213161671290485461142329688658143915991045636889399148983328930390085997771362423284396328701238150915189270210034647285772534845417689369293790063012 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p18_0_0,cap_Hlawka330_advB2Span2Cap64p18_1_3,cap_Hlawka330_advB2Span2Cap64p18_0_1,cap_Hlawka330_advB2Span2Cap64p18_0_2,cap_Hlawka330_advB2Span2Cap64p18_0_5,cap_Hlawka330_advB2Span2Cap64p18_0_3,cap_Hlawka330_advB2Span2Cap64p18_0_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p18_8_0 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 2046011283220405137289600818495005465189637046499995380542703920799367438602861066146911427823363204401065043346416876746448550767056420286491406114714862131428596069729255282929765003769392635200713756720460711224927024710045579893045051751424128 (-1100954508821772722949/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_8_1 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 1754404217413545481477197096374453591576657868124392274660735490083753174072594636501566118203158387016526309988166776976736764742317395831824540110846783710295333868544118314090597415907836823521780998138626036798524570458548602426972641655349377 (-530395964660605593/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_8_2 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 1870850566523515296838913456540755074044920082184574297247975878785177574057783945607548920059555528287467945103452672554852956349924999288210198879584614650640559330341692041484115100679072560195345916210624424020082605972753654099030746858684672 (-550243099227124296057/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_8_3 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 1858055271953172578112676798162247317284665775058167065372752915580224369575403563935542447452948971596250756509326873438119969448879167526284467449614806579492081547450994672635378974854619183699331605603108338639927415429223669702405332785631361 (-1073614105882555974039/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_8_4 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 2259476591155492030466049762967803795492059082992536578518555568021256569282757835523048851997683607501255940852036982313180739125967303564402415172854019415038011089673322923320207121825986925638846611880579893165815752812691307097650669750255877 (-1077081100508161907313/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_8_5 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 1977151219110682234380014933312350632225007268344711735256408103673629571611633237813193889277696463671135182886004471109826194822529429119748321663749635913066535644035797916785942927900325715260048509200428617791655464658673588529484834111017222 (-439478177999024385057/100000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p18_8 : ChartTree 32 7 :=
  .split 0 false
    (.split 2 false
      (.split 0 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p18_8_0)
        (.leaf leaf_Hlawka330_advB2Span2Cap64p18_8_1))
      (.split 0 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p18_8_2)
        (.leaf leaf_Hlawka330_advB2Span2Cap64p18_8_3)))
    (.split 0 true
      (.leaf leaf_Hlawka330_advB2Span2Cap64p18_8_4)
      (.leaf leaf_Hlawka330_advB2Span2Cap64p18_8_5))

private theorem support_Hlawka330_advB2Span2Cap64p18_8 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p18_8.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p18_8_0_valid : leaf_Hlawka330_advB2Span2Cap64p18_8_0.Valid model_Hlawka330_advB2Span2Cap64p18_8 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_8) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p18_8_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_8_1_valid : leaf_Hlawka330_advB2Span2Cap64p18_8_1.Valid model_Hlawka330_advB2Span2Cap64p18_8 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_8) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p18_8_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_8_2_valid : leaf_Hlawka330_advB2Span2Cap64p18_8_2.Valid model_Hlawka330_advB2Span2Cap64p18_8 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_8) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p18_8_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_8_3_valid : leaf_Hlawka330_advB2Span2Cap64p18_8_3.Valid model_Hlawka330_advB2Span2Cap64p18_8 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_8) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p18_8_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_8_4_valid : leaf_Hlawka330_advB2Span2Cap64p18_8_4.Valid model_Hlawka330_advB2Span2Cap64p18_8 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_8) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p18_8_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_8_5_valid : leaf_Hlawka330_advB2Span2Cap64p18_8_5.Valid model_Hlawka330_advB2Span2Cap64p18_8 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_8) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p18_8_5 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p18_8 : tree_Hlawka330_advB2Span2Cap64p18_8.Valid model_Hlawka330_advB2Span2Cap64p18_8 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p18_8_0_valid,leaf_Hlawka330_advB2Span2Cap64p18_8_1_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p18_8_2_valid,leaf_Hlawka330_advB2Span2Cap64p18_8_3_valid⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p18_8_4_valid,leaf_Hlawka330_advB2Span2Cap64p18_8_5_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p18_8 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p18_8.orders model_Hlawka330_advB2Span2Cap64p18_8.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p18_8,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p18_8.orders model_Hlawka330_advB2Span2Cap64p18_8.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p18_8.orders model_Hlawka330_advB2Span2Cap64p18_8.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p18_8.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p18_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p18_1_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p18_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p18_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p18_0_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p18_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p18_0_4_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p18_8.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p18_8.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p18_8,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p18_8.signs i (model_Hlawka330_advB2Span2Cap64p18_8.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p18_8 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p18_8,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p18_8 valid_Hlawka330_advB2Span2Cap64p18_8
private def model_Hlawka330_advB2Span2Cap64p18_9 : ChartReplay 128 8 3 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 145821333572722276975212991021522169365659903724961432087330371263005114986252114714847491855467362394982133061279690585412219687771639252235680679331998000889911874172648378365612701992266866487328892137572 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p18_0_1,cap_Hlawka330_advB2Span2Cap64p18_1_3,cap_Hlawka330_advB2Span2Cap64p18_0_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p18_9_0 : ReplayLeaf 8 3 := (decodeReplayLeaf 16 2837070993136586612718398389257917117323382973318404382601707511900763918481781092068602588104086608192699732500569692182389747080525864015314781442114245333368806139226088126601175079573087234973637206302470632392512121435880266599131268612587776 (-688915039787950977/156250000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p18_9_1 : ReplayLeaf 8 3 := (decodeReplayLeaf 16 2550015758822766712727239278222189394480734487095574062179730622253521937749348408322039674143334441460785065169589039756268159447818593273259734324461688976156203103658420274970508872182536438290774319025056233915361909640145135454677001536262402 (-2205283841239671755007/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p18_9 : ChartTree 8 3 :=
  .split 0 false
    (.leaf leaf_Hlawka330_advB2Span2Cap64p18_9_0)
    (.leaf leaf_Hlawka330_advB2Span2Cap64p18_9_1)

private theorem support_Hlawka330_advB2Span2Cap64p18_9 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p18_9.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p18_9_0_valid : leaf_Hlawka330_advB2Span2Cap64p18_9_0.Valid model_Hlawka330_advB2Span2Cap64p18_9 ((tailRatioRanges (1:ℚ)).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_9) (R:=(tailRatioRanges (1:ℚ)).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p18_9_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p18_9_1_valid : leaf_Hlawka330_advB2Span2Cap64p18_9_1.Valid model_Hlawka330_advB2Span2Cap64p18_9 ((tailRatioRanges (1:ℚ)).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p18_9) (R:=(tailRatioRanges (1:ℚ)).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p18_9_1 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p18_9 : tree_Hlawka330_advB2Span2Cap64p18_9.Valid model_Hlawka330_advB2Span2Cap64p18_9 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_Hlawka330_advB2Span2Cap64p18_9_0_valid,leaf_Hlawka330_advB2Span2Cap64p18_9_1_valid⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p18_9 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p18_9.orders model_Hlawka330_advB2Span2Cap64p18_9.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p18_9,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p18_9.orders model_Hlawka330_advB2Span2Cap64p18_9.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p18_9.orders model_Hlawka330_advB2Span2Cap64p18_9.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p18_9.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p18_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p18_1_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p18_0_5_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p18_9.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p18_9.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p18_9,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p18_9.signs i (model_Hlawka330_advB2Span2Cap64p18_9.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p18_9 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p18_9,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p18_9 valid_Hlawka330_advB2Span2Cap64p18_9
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (17/5 : ℝ)≤p) (hb : p≤(69/20 : ℝ))
    (i : Fin 10) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 10 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]]]
    let S : Fin 10 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,true],![true,false,false]],![![true,true,true],![true,false,true],![false,false,false]],![![true,true,true],![true,false,true],![true,false,true]],![![true,true,true],![true,false,true],![false,false,true]],![![true,true,true],![true,false,true],![true,false,false]],![![true,true,true],![true,false,true],![false,false,false]],![![true,true,true],![true,false,true],![true,false,true]],![![true,true,true],![true,false,true],![false,false,true]],![![true,true,true],![true,false,true],![true,false,false]],![![true,true,true],![true,false,true],![false,false,false]]]
    OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p18_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p18_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p18_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p18_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p18_4 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p18_5 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p18_6 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p18_7 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p18_8 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p18_9 p ha hb X h

#print axioms solution
