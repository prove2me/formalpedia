-- Prove2me | solution 1 for Hlawka330.advB2Span2Cap64p26
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:02:37.428123+00:00
-- url     : https://prove2.me/submissions/20a787e5-ae98-43ef-b932-e07ad6372c20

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
private def cap_Hlawka330_advB2Span2Cap64p26_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5395607/100000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p26_0_0_valid : cap_Hlawka330_advB2Span2Cap64p26_0_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p26_0_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p26_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(19915681/50000000:ℚ),(863841/4000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p26_0_1_valid : cap_Hlawka330_advB2Span2Cap64p26_0_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p26_0_1) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p26_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(19915681/50000000:ℚ),(1268841/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p26_0_2_valid : cap_Hlawka330_advB2Span2Cap64p26_0_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p26_0_2) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p26_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5395607/100000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p26_0_3_valid : cap_Hlawka330_advB2Span2Cap64p26_0_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p26_0_3) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p26_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(1268841/25000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p26_0_4_valid : cap_Hlawka330_advB2Span2Cap64p26_0_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p26_0_4) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p26_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3355939925491/5000000000000:ℚ),(38116687/100000000:ℚ),(38116687/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p26_0_5_valid : cap_Hlawka330_advB2Span2Cap64p26_0_5.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p26_0_5) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p26_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(863841/4000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p26_0_6_valid : cap_Hlawka330_advB2Span2Cap64p26_0_6.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p26_0_6) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p26_0 : ChartReplay 128 32 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 2014730033377568605928147141438099013818356437029543295040045828720922140319251059628627438739878870877847773074655913486323569975837005917093514598750521956047299518866481206487508265134100383835986601389705141411200133720669353027339559852557113451887682183951686273987174871532539863093188700785260439124686613911674838338905628123098108810106144942484980196547195995725782492982695745050329292282698394307622731485473826999206862294196947826705697673754369582521608762984114555490638633436250572823339799812817948402022990687238988765327270052650553027604552544058607913784762664462688842653682787614440077861694364041631230865561551199325405803108417822597947410292903916377428110755525595733154921959661477374572048490560708737573960893658621185167868617656731005329269157110302810545016694164404503635703059834517957109289 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p26_0_0,cap_Hlawka330_advB2Span2Cap64p26_0_1,cap_Hlawka330_advB2Span2Cap64p26_0_2,cap_Hlawka330_advB2Span2Cap64p26_0_3,cap_Hlawka330_advB2Span2Cap64p26_0_4,cap_Hlawka330_advB2Span2Cap64p26_0_5,cap_Hlawka330_advB2Span2Cap64p26_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p26_0_0 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 2154424888927921689132314672060787116549860209246392249393034032054665624643960943015967144464977795498282417806676571968311243083173047878794866607568146282242406358809121992330958427033061009693582390145431514326085287657664258953252894293704833 (-11031684708688186191/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p26_0_1 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 1884693364486173857142083418959078162713009405747239716315598257224840490970422308485130627651777814678276269236324005888280196429540314499901638414246814327633496673033814897594680634271173944300075626350733670599560984697680800658430409672454401 (-220520904591614480157/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p26_0_2 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 1571386834570321880048858554659974576845258104415270671232761845670106442610104096883996229911152063114286017999635723830035450143841665537052728294102033372520582784397508527222280985344551994935806694864880072354896522881799319713349660712755458 (-1098865539711351531519/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p26_0_3 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 2703879488594321701530556570535128342118239810058627116383011360848255812852216827655799909503857472618522488564238831690584891264162909760100266160601921380198076037062954268740835770040640710286583416042686432447506079517013515303532912044130434 (-417880152127281852909/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p26_0_4 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 1796174248683919339635497988292426643839598078799281350311049595494640070535271843069057454587637336251429841883555475736924108259342891748148009087801477102168095931490702640662224359154255120733660652006926887675920803830110148016645913718685957 (-220447553878866162273/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p26_0_5 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 2043379006382231301603745418802513073176075036518750210181106458866016767326296752669950461824883047676793754668654314071043051906753755474635882825257423764545525284090158869247925744070976012841740994345581187047469964113126042905094620461195394 (-2152756752856029757743/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p26_0_6 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 2382576889355397238953655888044717699844036398420964849993632874990392690914714558081981002134649478503458169828749748411640845837467700235850302195192408017186362827524583688378965980871465881831513099071635054589441785729957301122511228348600450 (-1092394937502509215551/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p26_0_7 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 2649542880858038758784349691837782178122688388774166967634608441305355414317085333981742708735213874399120491717990597791547837202991949869178735926676805273150853329075041878313750940041960594181763548597511006532215157851033328833178841893843074 (-2077714348675260540171/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p26_0 : ChartTree 32 7 :=
  .split 2 false
    (.split 0 false
      (.leaf leaf_Hlawka330_advB2Span2Cap64p26_0_0)
      (.split 1 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p26_0_1)
        (.split 0 true
          (.split 2 true
            (.leaf leaf_Hlawka330_advB2Span2Cap64p26_0_2)
            (.leaf leaf_Hlawka330_advB2Span2Cap64p26_0_3))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p26_0_4))))
    (.split 0 true
      (.split 0 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p26_0_5)
        (.leaf leaf_Hlawka330_advB2Span2Cap64p26_0_6))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p26_0_7))

private theorem support_Hlawka330_advB2Span2Cap64p26_0 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p26_0.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p26_0_0_valid : leaf_Hlawka330_advB2Span2Cap64p26_0_0.Valid model_Hlawka330_advB2Span2Cap64p26_0 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p26_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p26_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p26_0_1_valid : leaf_Hlawka330_advB2Span2Cap64p26_0_1.Valid model_Hlawka330_advB2Span2Cap64p26_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p26_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p26_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p26_0_2_valid : leaf_Hlawka330_advB2Span2Cap64p26_0_2.Valid model_Hlawka330_advB2Span2Cap64p26_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p26_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p26_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p26_0_3_valid : leaf_Hlawka330_advB2Span2Cap64p26_0_3.Valid model_Hlawka330_advB2Span2Cap64p26_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p26_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p26_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p26_0_4_valid : leaf_Hlawka330_advB2Span2Cap64p26_0_4.Valid model_Hlawka330_advB2Span2Cap64p26_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p26_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p26_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p26_0_5_valid : leaf_Hlawka330_advB2Span2Cap64p26_0_5.Valid model_Hlawka330_advB2Span2Cap64p26_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p26_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p26_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p26_0_6_valid : leaf_Hlawka330_advB2Span2Cap64p26_0_6.Valid model_Hlawka330_advB2Span2Cap64p26_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p26_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p26_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p26_0_7_valid : leaf_Hlawka330_advB2Span2Cap64p26_0_7.Valid model_Hlawka330_advB2Span2Cap64p26_0 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p26_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p26_0_7 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p26_0 : tree_Hlawka330_advB2Span2Cap64p26_0.Valid model_Hlawka330_advB2Span2Cap64p26_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_Hlawka330_advB2Span2Cap64p26_0_0_valid,⟨leaf_Hlawka330_advB2Span2Cap64p26_0_1_valid,⟨⟨leaf_Hlawka330_advB2Span2Cap64p26_0_2_valid,leaf_Hlawka330_advB2Span2Cap64p26_0_3_valid⟩,leaf_Hlawka330_advB2Span2Cap64p26_0_4_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p26_0_5_valid,leaf_Hlawka330_advB2Span2Cap64p26_0_6_valid⟩,leaf_Hlawka330_advB2Span2Cap64p26_0_7_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p26_0 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p26_0.orders model_Hlawka330_advB2Span2Cap64p26_0.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p26_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p26_0.orders model_Hlawka330_advB2Span2Cap64p26_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p26_0.orders model_Hlawka330_advB2Span2Cap64p26_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p26_0.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p26_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p26_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p26_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p26_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p26_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p26_0_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p26_0_6_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p26_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p26_0.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p26_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p26_0.signs i (model_Hlawka330_advB2Span2Cap64p26_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p26_0 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p26_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p26_0 valid_Hlawka330_advB2Span2Cap64p26_0
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (17/5 : ℝ)≤p) (hb : p≤(69/20 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,2,0]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,false],![true,true,false]]]
    OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p26_0 p ha hb X h

#print axioms solution
