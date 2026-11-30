-- Prove2me | solution 1 for Hlawka330.advB2Span2Cap64p25
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:59:57.433226+00:00
-- url     : https://prove2.me/submissions/ef46d59e-9f81-4a98-9147-499219922004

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
private def cap_Hlawka330_advB2Span2Cap64p25_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5395607/100000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p25_0_0_valid : cap_Hlawka330_advB2Span2Cap64p25_0_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p25_0_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p25_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(19915681/50000000:ℚ),(1268841/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p25_0_1_valid : cap_Hlawka330_advB2Span2Cap64p25_0_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p25_0_1) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p25_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3355939925491/5000000000000:ℚ),(38116687/100000000:ℚ),(38116687/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p25_0_2_valid : cap_Hlawka330_advB2Span2Cap64p25_0_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p25_0_2) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p25_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5395607/100000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p25_0_3_valid : cap_Hlawka330_advB2Span2Cap64p25_0_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p25_0_3) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p25_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(1268841/25000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p25_0_4_valid : cap_Hlawka330_advB2Span2Cap64p25_0_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p25_0_4) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p25_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3630906925491/5000000000000:ℚ),(27118007/100000000:ℚ),(38116687/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p25_0_5_valid : cap_Hlawka330_advB2Span2Cap64p25_0_5.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p25_0_5) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(3760177059773/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(3760177059773/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p25_0_6 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(582070203489/1000000000000:ℚ),(24557683/50000000:ℚ),(6788577/20000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p25_0_6_valid : cap_Hlawka330_advB2Span2Cap64p25_0_6.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p25_0_6) (p:=(17/5:ℚ)) (caps:=![⟨(3760177059773/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(3760177059773/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p25_0 : ChartReplay 128 86 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,true,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 1250255030047086111240509861617057212384036129963432432350233044428740004867577623841420054022786730297959650686508312162528020129948732345712714788978044405174376712531118090370698571601128052758371297729502591378756707994397150800898997749239985953611811555297747286118183822777144759127716562722872914966992959868974285138839360441936462930292076677389208602928816646243510004957648952298982463169405322088014363633690377692286550249617015290457354419483711599843747859224191301820005077087892859421071365872369487168977211679545945688448979735434164211800855106587491545701571469028391393624794282668645578156688393851491116006233984051092885051209453784620788288455672491451545458758561123308998078265975215138800704299227298182978539174792826081598677330270717075789814060610146400513975463656798476042869334586274109909794587458775022972865802045646801788559665835261122494173108932417026321349119833763310382873625407714387962859098619623758567510793405153605701803554952756107449110399654763657921089417812489378403644177497235371150334248462318084834183716491074327083427619730963038092068266188658460770026706467422598046307178502897741822094954299338269820141142266240359223755630765265135442962291605480092891405915277413301359253555394254509769143043884450589284091817037891200839981788811539267239625995265181099295321425766537347528544923943828930840586712477820164993809469764244279459989266133126019351867498254269084275615876714255359955487915551975045413956931678345030966365711027598814321129531682370748791452040655985696173549531093473402941359710605521141697864730790398222488824284011139681469876175433859935484403011580012953259035745435546442600538967574537963629788468838183309867448539985433129846500192513415382298363310308322650882949951704279194283571513208514899240460257977760409232444473863523400043889132022566673596016419795319970116043237314232987780040404847357772178202521915817557756022552335722887630735020594193349192274118072891224896720623184251568075998206967144915459937752841701212970454638396946557919538928714790013105870787190915068621215160871874895703000079230603252029622764450216207209216984424534696599818000289386319832494735395637544990442199577955952074920121627020194 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p25_0_0,cap_Hlawka330_advB2Span2Cap64p25_0_1,cap_Hlawka330_advB2Span2Cap64p25_0_2,cap_Hlawka330_advB2Span2Cap64p25_0_3,cap_Hlawka330_advB2Span2Cap64p25_0_4,cap_Hlawka330_advB2Span2Cap64p25_0_5,cap_Hlawka330_advB2Span2Cap64p25_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p25_0_0 : ReplayLeaf 86 7 := (decodeReplayLeaf 16 3790188328591215066939625700081141320841878306893403467585089197355630177289564818146381174644970910149866777332544129042670653200127766602176663859298772617853716554351681615536844198332375346990537607996820040253698169888124774485520613849878661 (-10913536269853491/2500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p25_0_1 : ReplayLeaf 86 7 := (decodeReplayLeaf 16 3654299898727095834291269730363285926555517765263321489565284272064706418122298588534215683732605202387279221986792451802741143422762486629937412289120182228873982348576572516012401724300077022721921140298095046430709691129372730221711222024474759 (-2630564166905018007/625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p25_0_2 : ReplayLeaf 86 7 := (decodeReplayLeaf 16 3822910828012631947962956327519141690952344390092323699647444853266179150943977185647944170525744011320852298500303270586547241277338697635267401276494344759960398855019577379433035089754141495827464221489552191800750185871833101181614806011810306 (-88062065294510284917/20000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p25_0_3 : ReplayLeaf 86 7 := (decodeReplayLeaf 16 2267455521597716880762027629458371456774622051108357374209687302768485130759680964044821393254068873320354220827982578979186110272800599262578567628391135179962948008056357509561032886572134131171437141592478866101332076802419531897938346279678081 (-1096985093392253903079/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p25_0_4 : ReplayLeaf 86 7 := (decodeReplayLeaf 16 2825445987193076521825893043615762321723691885771509063048424908800105448681593591917245303575253348180166655182350248386951841624061706989164069750258127590171310052775067199773040720816542214878512587674201888253305552456750258163532341111386243 (-270277160050881908979/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p25_0_5 : ReplayLeaf 86 7 := (decodeReplayLeaf 16 1652436029063348908886870824157279548343764036086758804285935211942625351659150238620519225155984017452774877054809635718689462663885120134107533104778995425561666178374834974524936485931158146136096635858454670143044927402615208465969308613157122 (-2206746762929074542633/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p25_0_6 : ReplayLeaf 86 7 := (decodeReplayLeaf 16 2089903931022669531509613806717497881173369762312077166853745559825600470428425093638030918495082567512828920514459322484066550233745641933459663569194967859245498245702255330008823523782290300961176709540770288328165572368117255446786720343879813 (-1081336029055372722351/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p25_0_7 : ReplayLeaf 86 7 := (decodeReplayLeaf 16 2087851146313803600707152517471469333333698271861583662509363235092385787495983345297597685145015197044806728601619594016851563851995201468354089349532156125793016325882885775992775692552765832244110735188006650099740267679614549506508604402765957 (-1080621565107085332507/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p25_0_8 : ReplayLeaf 86 7 := (decodeReplayLeaf 16 3452026279985107473190844112157556793288456687463481680447013214939738298124410600467903836380730461083286479528664737981625096087214169920734789788399925358361481864768198587449284360123395037494481373213822580700099563684260107704163518610497671 (-1379218628346227889/312500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p25_0_9 : ReplayLeaf 86 7 := (decodeReplayLeaf 16 2094565784753851496637903731765902447168679481093636906844557743362659308196795968007060809021182566881977292951521871794539795981098188208442671302029698027163914920815849814637546801062516991479077003777364742452700686627029887355650940203733251 (-220237048746993710499/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p25_0_10 : ReplayLeaf 86 7 := (decodeReplayLeaf 16 2639004370563117474260734510598134080589238673044366744931069356307576963311266430816455861159620601520477427664360818515751397595302851917666171614509784271868939671670414829779899037094118465112278404950729285789738812373867786813670963596984450 (-218606773259532645111/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p25_0_11 : ReplayLeaf 86 7 := (decodeReplayLeaf 16 2225936139947998685354800240998334900303362417369646268140231761532246166466409988270091784785429999686807639737939046351601863034197369953462545472234193885695058410606436554843676086375001668962371375944745596309183782267627012785663909658136833 (-34292685558961193991/7812500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p25_0_12 : ReplayLeaf 86 7 := (decodeReplayLeaf 16 1620148643630609244259199292150919874601843706842673841875859913482560413787338081067546914435516497483794467022891985017532021261272645423915386214574072933188832100535831188137186902987572039577368010100041791614935803062099323089920347001401602 (-550217164918549035579/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p25_0_13 : ReplayLeaf 86 7 := (decodeReplayLeaf 16 2167201169238358744668007241711882188257602793682838180238995729848799847005758410056070410669994848417124832781673832849757807167183210983741907794066782839641388939297452420228741738526151872189042461457346160682091313758583135944003310727745795 (-1090591732295179598223/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p25_0_14 : ReplayLeaf 86 7 := (decodeReplayLeaf 16 1992948917414086236443041866464973897827655167831303913371550514224504210490420313404310816925971009760181977841520559387310297324042566390812022195055955782582381524645683487327409085091864040923206564604562202590550258670345210919455686424396035 (-545647941732458001507/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p25_0_15 : ReplayLeaf 86 7 := (decodeReplayLeaf 16 2515684314403172406705201488107431751875282399116755274465041219461161341293985252048800277575331955731309702676618302634061310827573791602581961344649188941576413754911396187358139332625399423693484812224239033100909275880486194288468669153689729 (-1103038382047527216333/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p25_0_16 : ReplayLeaf 86 7 := (decodeReplayLeaf 16 2770069638050028996944497838336170591174509512932814482104399213444470590941119453165612063243184929200031199205310674584680838271013055340194741798991661843960445866590292953298459734627422493470760348786035839627574034311489861542829812899840257 (-107790448876153887/25000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p25_0_17 : ReplayLeaf 86 7 := (decodeReplayLeaf 16 1392944725458377099224913361692739306241915132748267966806654841419812274215960662106516865009911241960767584036335360343205262830360914262808951257575253726285908622933218902434297087119723758494523027601116414168850828802628788427925783735116033 (-551108484659906659203/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p25_0_18 : ReplayLeaf 86 7 := (decodeReplayLeaf 16 2562960146028319661130621912610450123108303490744902485553685069275914736119475934655164138415102172588505398402213447039647299429910802610804111815835487276833028234556868896242200171982031887648340957608705488326946105349276880791926850364834050 (-43403503504598433/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p25_0_19 : ReplayLeaf 86 7 := (decodeReplayLeaf 16 911736628386148652660834052941248947387251883335622230387344425191336415494979900566609800462549617391616578391160251891422067632943087654900164189165321332007971848840577338419678501613445995813092559713212393810467474891202955462846648003952898 (-21995573389158791991/5000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p25_0 : ChartTree 86 7 :=
  .split 2 false
    (.split 1 false
      (.leaf leaf_Hlawka330_advB2Span2Cap64p25_0_0)
      (.split 1 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p25_0_1)
        (.leaf leaf_Hlawka330_advB2Span2Cap64p25_0_2)))
    (.split 1 false
      (.split 2 true
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p25_0_3)
          (.split 0 true
            (.leaf leaf_Hlawka330_advB2Span2Cap64p25_0_4)
            (.leaf leaf_Hlawka330_advB2Span2Cap64p25_0_5)))
        (.split 1 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p25_0_6)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p25_0_7)))
      (.split 1 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p25_0_8)
        (.split 2 true
          (.split 0 false
            (.split 0 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p25_0_9)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p25_0_10))
            (.split 0 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p25_0_11)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p25_0_12)))
          (.split 0 false
            (.split 0 true
              (.split 1 false
                (.leaf leaf_Hlawka330_advB2Span2Cap64p25_0_13)
                (.leaf leaf_Hlawka330_advB2Span2Cap64p25_0_14))
              (.leaf leaf_Hlawka330_advB2Span2Cap64p25_0_15))
            (.split 0 true
              (.split 2 false
                (.leaf leaf_Hlawka330_advB2Span2Cap64p25_0_16)
                (.leaf leaf_Hlawka330_advB2Span2Cap64p25_0_17))
              (.split 2 false
                (.leaf leaf_Hlawka330_advB2Span2Cap64p25_0_18)
                (.leaf leaf_Hlawka330_advB2Span2Cap64p25_0_19)))))))

private theorem support_Hlawka330_advB2Span2Cap64p25_0 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p25_0.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p25_0_0_valid : leaf_Hlawka330_advB2Span2Cap64p25_0_0.Valid model_Hlawka330_advB2Span2Cap64p25_0 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p25_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p25_0_1_valid : leaf_Hlawka330_advB2Span2Cap64p25_0_1.Valid model_Hlawka330_advB2Span2Cap64p25_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p25_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p25_0_2_valid : leaf_Hlawka330_advB2Span2Cap64p25_0_2.Valid model_Hlawka330_advB2Span2Cap64p25_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p25_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p25_0_3_valid : leaf_Hlawka330_advB2Span2Cap64p25_0_3.Valid model_Hlawka330_advB2Span2Cap64p25_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p25_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p25_0_4_valid : leaf_Hlawka330_advB2Span2Cap64p25_0_4.Valid model_Hlawka330_advB2Span2Cap64p25_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p25_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p25_0_5_valid : leaf_Hlawka330_advB2Span2Cap64p25_0_5.Valid model_Hlawka330_advB2Span2Cap64p25_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p25_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p25_0_6_valid : leaf_Hlawka330_advB2Span2Cap64p25_0_6.Valid model_Hlawka330_advB2Span2Cap64p25_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p25_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p25_0_7_valid : leaf_Hlawka330_advB2Span2Cap64p25_0_7.Valid model_Hlawka330_advB2Span2Cap64p25_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p25_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p25_0_8_valid : leaf_Hlawka330_advB2Span2Cap64p25_0_8.Valid model_Hlawka330_advB2Span2Cap64p25_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p25_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p25_0_9_valid : leaf_Hlawka330_advB2Span2Cap64p25_0_9.Valid model_Hlawka330_advB2Span2Cap64p25_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p25_0_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p25_0_10_valid : leaf_Hlawka330_advB2Span2Cap64p25_0_10.Valid model_Hlawka330_advB2Span2Cap64p25_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p25_0_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p25_0_11_valid : leaf_Hlawka330_advB2Span2Cap64p25_0_11.Valid model_Hlawka330_advB2Span2Cap64p25_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p25_0_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p25_0_12_valid : leaf_Hlawka330_advB2Span2Cap64p25_0_12.Valid model_Hlawka330_advB2Span2Cap64p25_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p25_0_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p25_0_13_valid : leaf_Hlawka330_advB2Span2Cap64p25_0_13.Valid model_Hlawka330_advB2Span2Cap64p25_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 0 true false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p25_0_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p25_0_14_valid : leaf_Hlawka330_advB2Span2Cap64p25_0_14.Valid model_Hlawka330_advB2Span2Cap64p25_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 0 true false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p25_0_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p25_0_15_valid : leaf_Hlawka330_advB2Span2Cap64p25_0_15.Valid model_Hlawka330_advB2Span2Cap64p25_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p25_0_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p25_0_16_valid : leaf_Hlawka330_advB2Span2Cap64p25_0_16.Valid model_Hlawka330_advB2Span2Cap64p25_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p25_0_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p25_0_17_valid : leaf_Hlawka330_advB2Span2Cap64p25_0_17.Valid model_Hlawka330_advB2Span2Cap64p25_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p25_0_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p25_0_18_valid : leaf_Hlawka330_advB2Span2Cap64p25_0_18.Valid model_Hlawka330_advB2Span2Cap64p25_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p25_0_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p25_0_19_valid : leaf_Hlawka330_advB2Span2Cap64p25_0_19.Valid model_Hlawka330_advB2Span2Cap64p25_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p25_0_19 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p25_0 : tree_Hlawka330_advB2Span2Cap64p25_0.Valid model_Hlawka330_advB2Span2Cap64p25_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_Hlawka330_advB2Span2Cap64p25_0_0_valid,⟨leaf_Hlawka330_advB2Span2Cap64p25_0_1_valid,leaf_Hlawka330_advB2Span2Cap64p25_0_2_valid⟩⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p25_0_3_valid,⟨leaf_Hlawka330_advB2Span2Cap64p25_0_4_valid,leaf_Hlawka330_advB2Span2Cap64p25_0_5_valid⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p25_0_6_valid,leaf_Hlawka330_advB2Span2Cap64p25_0_7_valid⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p25_0_8_valid,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p25_0_9_valid,leaf_Hlawka330_advB2Span2Cap64p25_0_10_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p25_0_11_valid,leaf_Hlawka330_advB2Span2Cap64p25_0_12_valid⟩⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p25_0_13_valid,leaf_Hlawka330_advB2Span2Cap64p25_0_14_valid⟩,leaf_Hlawka330_advB2Span2Cap64p25_0_15_valid⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p25_0_16_valid,leaf_Hlawka330_advB2Span2Cap64p25_0_17_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p25_0_18_valid,leaf_Hlawka330_advB2Span2Cap64p25_0_19_valid⟩⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p25_0 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,true,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p25_0.orders model_Hlawka330_advB2Span2Cap64p25_0.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p25_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p25_0.orders model_Hlawka330_advB2Span2Cap64p25_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p25_0.orders model_Hlawka330_advB2Span2Cap64p25_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p25_0.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p25_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p25_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p25_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p25_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p25_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p25_0_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p25_0_6_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p25_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p25_0.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p25_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p25_0.signs i (model_Hlawka330_advB2Span2Cap64p25_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p25_0 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p25_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p25_0 valid_Hlawka330_advB2Span2Cap64p25_0

private def model_Hlawka330_advB2Span2Cap64p25_1 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 75051899415113920463274817291435043750566609865389999305173730898780983667916 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p25_1_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3325051240273345958572725849169265636592809363230356452632046173075394787834584613369887511323079472150264708748096501105716869073833548658508355598236154889802189869556142042816438884015729468582766674365318199220745908866545947620115369779556386 (-549204122914506036657/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p25_1 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p25_1_0

private theorem support_Hlawka330_advB2Span2Cap64p25_1 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p25_1.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p25_1_0_valid : leaf_Hlawka330_advB2Span2Cap64p25_1_0.Valid model_Hlawka330_advB2Span2Cap64p25_1 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_1) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p25_1_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p25_1 : tree_Hlawka330_advB2Span2Cap64p25_1.Valid model_Hlawka330_advB2Span2Cap64p25_1 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p25_1_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p25_1 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p25_1.orders model_Hlawka330_advB2Span2Cap64p25_1.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p25_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p25_1.orders model_Hlawka330_advB2Span2Cap64p25_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p25_1.orders model_Hlawka330_advB2Span2Cap64p25_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p25_1.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p25_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p25_1.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p25_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p25_1.signs i (model_Hlawka330_advB2Span2Cap64p25_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p25_1 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p25_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p25_1 valid_Hlawka330_advB2Span2Cap64p25_1

private def model_Hlawka330_advB2Span2Cap64p25_2 : ChartReplay 128 5 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,true,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 1704230615289085027063806374660567548555121596186091010685865903944816139902628564630402368201579547580038032384769345698470275647 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p25_2_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 16 3651479510950507049336089726281322762173404170898472517880498467915806214418043815261564198968921448926928292028262053669541462806192120070575638494901460150567722633092090243137162305569270085654898940650638809756532844178409563593739669423448098 (-52570677480999711/12500000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p25_2 : ChartTree 5 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p25_2_0

private theorem support_Hlawka330_advB2Span2Cap64p25_2 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p25_2.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p25_2_0_valid : leaf_Hlawka330_advB2Span2Cap64p25_2_0.Valid model_Hlawka330_advB2Span2Cap64p25_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_2) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p25_2_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p25_2 : tree_Hlawka330_advB2Span2Cap64p25_2.Valid model_Hlawka330_advB2Span2Cap64p25_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p25_2_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p25_2 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,true,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p25_2.orders model_Hlawka330_advB2Span2Cap64p25_2.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p25_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p25_2.orders model_Hlawka330_advB2Span2Cap64p25_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p25_2.orders model_Hlawka330_advB2Span2Cap64p25_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p25_2.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p25_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p25_2.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p25_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p25_2.signs i (model_Hlawka330_advB2Span2Cap64p25_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p25_2 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p25_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p25_2 valid_Hlawka330_advB2Span2Cap64p25_2

private def model_Hlawka330_advB2Span2Cap64p25_3 : ChartReplay 128 6 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 127375137191699296299578163639918072260633908031964750336108308448162642262927030075399137638931802020983908054122508389999753775068118107194968120985558684 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p25_3_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 3507901479957914152799548201862153153144862553504173528011299904998377217638421942939390314105484499721637029330680729777116758691302462225364987227381149771179427428120745020730377671826702134750174046757247993163477255528204385347815272318599202 (-50503572370487043/12500000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p25_3 : ChartTree 6 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p25_3_0

private theorem support_Hlawka330_advB2Span2Cap64p25_3 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p25_3.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p25_3_0_valid : leaf_Hlawka330_advB2Span2Cap64p25_3_0.Valid model_Hlawka330_advB2Span2Cap64p25_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_3) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p25_3_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p25_3 : tree_Hlawka330_advB2Span2Cap64p25_3.Valid model_Hlawka330_advB2Span2Cap64p25_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p25_3_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p25_3 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p25_3.orders model_Hlawka330_advB2Span2Cap64p25_3.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p25_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p25_3.orders model_Hlawka330_advB2Span2Cap64p25_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p25_3.orders model_Hlawka330_advB2Span2Cap64p25_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p25_3.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p25_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p25_3.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p25_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p25_3.signs i (model_Hlawka330_advB2Span2Cap64p25_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p25_3 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p25_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p25_3 valid_Hlawka330_advB2Span2Cap64p25_3

private def model_Hlawka330_advB2Span2Cap64p25_4 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,true,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 155766823783156140592151729906803521620524349676236406718879527199217530295056 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p25_4_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 1470329429269634493191925258512660016337797770148983049990644135751345621765721371186510363661231472326428563868308159714536673509782510696487121408452418445828117442824959111672406942626273953715482965888020572012949374132148527458249037323034624 (-1309200447976134831/312500000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p25_4 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p25_4_0

private theorem support_Hlawka330_advB2Span2Cap64p25_4 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p25_4.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p25_4_0_valid : leaf_Hlawka330_advB2Span2Cap64p25_4_0.Valid model_Hlawka330_advB2Span2Cap64p25_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_4) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p25_4_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p25_4 : tree_Hlawka330_advB2Span2Cap64p25_4.Valid model_Hlawka330_advB2Span2Cap64p25_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p25_4_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p25_4 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,true,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p25_4.orders model_Hlawka330_advB2Span2Cap64p25_4.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p25_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p25_4.orders model_Hlawka330_advB2Span2Cap64p25_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p25_4.orders model_Hlawka330_advB2Span2Cap64p25_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p25_4.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p25_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p25_4.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p25_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p25_4.signs i (model_Hlawka330_advB2Span2Cap64p25_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p25_4 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p25_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p25_4 valid_Hlawka330_advB2Span2Cap64p25_4

private def model_Hlawka330_advB2Span2Cap64p25_5 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 167368262450275320144331334143894664916055726512658626394433427236884240269912 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p25_5_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 11 1201091355931555033687010187788772816281883129263736733213176838507234102982872711855783815551070705745819547968179541510205977888462657669352868018924749407345807949824 (-544850396407864590261/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p25_5 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p25_5_0

private theorem support_Hlawka330_advB2Span2Cap64p25_5 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p25_5.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p25_5_0_valid : leaf_Hlawka330_advB2Span2Cap64p25_5_0.Valid model_Hlawka330_advB2Span2Cap64p25_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_5) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p25_5_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p25_5 : tree_Hlawka330_advB2Span2Cap64p25_5.Valid model_Hlawka330_advB2Span2Cap64p25_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p25_5_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p25_5 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p25_5.orders model_Hlawka330_advB2Span2Cap64p25_5.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p25_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p25_5.orders model_Hlawka330_advB2Span2Cap64p25_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p25_5.orders model_Hlawka330_advB2Span2Cap64p25_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p25_5.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p25_5.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p25_5.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p25_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p25_5.signs i (model_Hlawka330_advB2Span2Cap64p25_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p25_5 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p25_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p25_5 valid_Hlawka330_advB2Span2Cap64p25_5

private def model_Hlawka330_advB2Span2Cap64p25_6 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,true,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p25_6_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 13 29381346818041862530117023666267251156188578927063715085200929373565765741602115116030805344963445846008496458052813564530441287295774662088600773025373716955190877608804244127663387487878527102414848 (-2020190448772881/500000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p25_6 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p25_6_0

private theorem support_Hlawka330_advB2Span2Cap64p25_6 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p25_6.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p25_6_0_valid : leaf_Hlawka330_advB2Span2Cap64p25_6_0.Valid model_Hlawka330_advB2Span2Cap64p25_6 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_6) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p25_6_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p25_6 : tree_Hlawka330_advB2Span2Cap64p25_6.Valid model_Hlawka330_advB2Span2Cap64p25_6 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p25_6_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p25_6 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,true,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p25_6.orders model_Hlawka330_advB2Span2Cap64p25_6.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p25_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p25_6.orders model_Hlawka330_advB2Span2Cap64p25_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p25_6.orders model_Hlawka330_advB2Span2Cap64p25_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p25_6.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p25_6.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p25_6.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p25_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p25_6.signs i (model_Hlawka330_advB2Span2Cap64p25_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p25_6 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p25_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p25_6 valid_Hlawka330_advB2Span2Cap64p25_6

private def model_Hlawka330_advB2Span2Cap64p25_7 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,true,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p25_7_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 12 3539144409138789911407568475621858716487437753171883784310471415617036778168452854375413810024868985176473190007781454311988824096640475794434049210380462990476119167007251907651653632 (-181994342888935311/50000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p25_7 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p25_7_0

private theorem support_Hlawka330_advB2Span2Cap64p25_7 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p25_7.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p25_7_0_valid : leaf_Hlawka330_advB2Span2Cap64p25_7_0.Valid model_Hlawka330_advB2Span2Cap64p25_7 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_7) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p25_7_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p25_7 : tree_Hlawka330_advB2Span2Cap64p25_7.Valid model_Hlawka330_advB2Span2Cap64p25_7 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p25_7_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p25_7 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,true,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p25_7.orders model_Hlawka330_advB2Span2Cap64p25_7.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p25_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p25_7.orders model_Hlawka330_advB2Span2Cap64p25_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p25_7.orders model_Hlawka330_advB2Span2Cap64p25_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p25_7.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p25_7.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p25_7.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p25_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p25_7.signs i (model_Hlawka330_advB2Span2Cap64p25_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p25_7 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p25_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p25_7 valid_Hlawka330_advB2Span2Cap64p25_7

private def model_Hlawka330_advB2Span2Cap64p25_8 : ChartReplay 128 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 14766428361400922482987021048577549184144188345433285987199206898872372149810901862694178157947776298772 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p25_8_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 430075262614073057500710182087938818658496194814119858983478445017185327690211393064747737552932535829109981350755982275199986231469798348351782500659780408486788428465093446695632044171026329005276592270577761893813049262500052234977537356349440 (-217399405633737291/50000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p25_8 : ChartTree 4 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p25_8_0

private theorem support_Hlawka330_advB2Span2Cap64p25_8 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p25_8.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p25_8_0_valid : leaf_Hlawka330_advB2Span2Cap64p25_8_0.Valid model_Hlawka330_advB2Span2Cap64p25_8 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_8) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p25_8_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p25_8 : tree_Hlawka330_advB2Span2Cap64p25_8.Valid model_Hlawka330_advB2Span2Cap64p25_8 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p25_8_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p25_8 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p25_8.orders model_Hlawka330_advB2Span2Cap64p25_8.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p25_8,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p25_8.orders model_Hlawka330_advB2Span2Cap64p25_8.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p25_8.orders model_Hlawka330_advB2Span2Cap64p25_8.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p25_8.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p25_8.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p25_8.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p25_8,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p25_8.signs i (model_Hlawka330_advB2Span2Cap64p25_8.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p25_8 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p25_8,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p25_8 valid_Hlawka330_advB2Span2Cap64p25_8

private def model_Hlawka330_advB2Span2Cap64p25_9 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p25_9_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 14 104941665843301745766324195447466642116437856829620195069423224797621886536769335177869040832260942226754061138395936911217664377064988241130905527167476388013066601479244093457383398933895365527718805016680211968000 (-2129871789553972843323/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p25_9 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p25_9_0

private theorem support_Hlawka330_advB2Span2Cap64p25_9 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p25_9.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p25_9_0_valid : leaf_Hlawka330_advB2Span2Cap64p25_9_0.Valid model_Hlawka330_advB2Span2Cap64p25_9 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_9) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p25_9_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p25_9 : tree_Hlawka330_advB2Span2Cap64p25_9.Valid model_Hlawka330_advB2Span2Cap64p25_9 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p25_9_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p25_9 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p25_9.orders model_Hlawka330_advB2Span2Cap64p25_9.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p25_9,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p25_9.orders model_Hlawka330_advB2Span2Cap64p25_9.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p25_9.orders model_Hlawka330_advB2Span2Cap64p25_9.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p25_9.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p25_9.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p25_9.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p25_9,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p25_9.signs i (model_Hlawka330_advB2Span2Cap64p25_9.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p25_9 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p25_9,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p25_9 valid_Hlawka330_advB2Span2Cap64p25_9
private def cap_Hlawka330_advB2Span2Cap64p25_10_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(863841/4000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p25_10_4_valid : cap_Hlawka330_advB2Span2Cap64p25_10_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p25_10_4) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p25_10 : ChartReplay 128 36 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,true,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 5510469168748019857308273532575333911753814847563660158772633084113374686737456908639795927784100535872124778169647308869938852026501457331687821180611198845205654749550646219655071716815711537306825802055007973944530736254055558090235733277882458979253296192120748735545105107723667055246386364082275634684748233488615536643444506567287585824924714906487258209108335382470865443032198477107582256377440043891012799303419888767334138138236667194222018508056195015782554163799072072983571661312387828745461903080463773253295474518115479325480445358802230387104702035853691818096666920224019964913471055584974996138861639363168759412867156895426383986087959451867787921997489053811612980732106777279426835339014285329057859126486281473395048138325854655841833881297226662234191966832633993469515603487166003908301997417323405312984803665852347742146798784778491905641126545820113288022948899518398890102622679687542529797799280148705 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p25_0_0,cap_Hlawka330_advB2Span2Cap64p25_0_1,cap_Hlawka330_advB2Span2Cap64p25_0_3,cap_Hlawka330_advB2Span2Cap64p25_0_2,cap_Hlawka330_advB2Span2Cap64p25_10_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p25_10_0 : ReplayLeaf 36 5 := (decodeReplayLeaf 16 2235316265063726303407005348811026623110944482263167514830558185572085551378680731105934038223469217822341056168627179847757916042243988580507282671709158198286982768406717671295845601803894822779140170299215292452218610989826715293804668684812421 (-2207643233843302634763/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p25_10_1 : ReplayLeaf 36 5 := (decodeReplayLeaf 16 1618353202603761949292443307378800758908640425964264825446419262235406126640982976007088576874272957644858471088692064556149723746051324743292437101436730503874972686985837822680706504454012255401022111871531780676557537588233474392274651731350017 (-2201992992550539623931/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p25_10_2 : ReplayLeaf 36 5 := (decodeReplayLeaf 16 1172714664787270564860993249347516429607543441943640809562298577455692552853641955149608155762578251990433958864884013372361402687225454310347116611455157777780761500519728390550518933944040299518047502325672550575536413224707025618522038564438150 (-548992105731753664929/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p25_10_3 : ReplayLeaf 36 5 := (decodeReplayLeaf 16 1823294261541284867624221261714908506925655173634713868485952569832405956183132434762543165567650534577049497352190901121936418239979388887538683188240755226220221324814700172231499607638471559696120110691516680148852119749266378593914460118987267 (-2197407258364089713097/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p25_10_4 : ReplayLeaf 36 5 := (decodeReplayLeaf 16 3128094972337608348679999504732694186067942633503551290201017829594057732851691728254101390979397753472480833037800774006489185151468063213682046030205455703902446167042425006756524777257741360198387137732602266124582332276822676449825748885557382 (-527460924796536138819/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p25_10_5 : ReplayLeaf 36 5 := (decodeReplayLeaf 16 2990235987926983840145029348078194854016850443833855361062119836977288476684728966266659245047060868815329263631268375762935250460699457956697634577217986196615837541336026985044762651981072447024977698799327681767898077453104065386750502841905286 (-425803253114763858549/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p25_10_6 : ReplayLeaf 36 5 := (decodeReplayLeaf 16 3131253240908037660996214895694634122073759555659985386477830601980718264782561097265238579650468761490444561365135724484881226717952567190231807285998432166647763888611572598876866261743468498328803108285943352223430937828490230807681298510082182 (-2170636390946932498071/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p25_10_7 : ReplayLeaf 36 5 := (decodeReplayLeaf 16 3428969249812669968368635208210667465989012296330680674658835777344149220461549824703857388147489213725031773570052315669517213228756269577991825549432928861834714706376077172464006595266718596151269739707073336703468658305946623871318904911249542 (-197468713849073229/50000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p25_10 : ChartTree 36 5 :=
  .split 2 true
    (.split 1 false
      (.leaf leaf_Hlawka330_advB2Span2Cap64p25_10_0)
      (.split 1 true
        (.split 2 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p25_10_1)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p25_10_2))
        (.split 2 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p25_10_3)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p25_10_4))))
    (.split 1 true
      (.split 1 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p25_10_5)
        (.leaf leaf_Hlawka330_advB2Span2Cap64p25_10_6))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p25_10_7))

private theorem support_Hlawka330_advB2Span2Cap64p25_10 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p25_10.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p25_10_0_valid : leaf_Hlawka330_advB2Span2Cap64p25_10_0.Valid model_Hlawka330_advB2Span2Cap64p25_10 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_10) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p25_10_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p25_10_1_valid : leaf_Hlawka330_advB2Span2Cap64p25_10_1.Valid model_Hlawka330_advB2Span2Cap64p25_10 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true false).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p25_10_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p25_10_2_valid : leaf_Hlawka330_advB2Span2Cap64p25_10_2.Valid model_Hlawka330_advB2Span2Cap64p25_10 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p25_10_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p25_10_3_valid : leaf_Hlawka330_advB2Span2Cap64p25_10_3.Valid model_Hlawka330_advB2Span2Cap64p25_10 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p25_10_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p25_10_4_valid : leaf_Hlawka330_advB2Span2Cap64p25_10_4.Valid model_Hlawka330_advB2Span2Cap64p25_10 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p25_10_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p25_10_5_valid : leaf_Hlawka330_advB2Span2Cap64p25_10_5.Valid model_Hlawka330_advB2Span2Cap64p25_10 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_10) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 true false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p25_10_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p25_10_6_valid : leaf_Hlawka330_advB2Span2Cap64p25_10_6.Valid model_Hlawka330_advB2Span2Cap64p25_10 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_10) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p25_10_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p25_10_7_valid : leaf_Hlawka330_advB2Span2Cap64p25_10_7.Valid model_Hlawka330_advB2Span2Cap64p25_10 (((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_10) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p25_10_7 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p25_10 : tree_Hlawka330_advB2Span2Cap64p25_10.Valid model_Hlawka330_advB2Span2Cap64p25_10 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_Hlawka330_advB2Span2Cap64p25_10_0_valid,⟨⟨leaf_Hlawka330_advB2Span2Cap64p25_10_1_valid,leaf_Hlawka330_advB2Span2Cap64p25_10_2_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p25_10_3_valid,leaf_Hlawka330_advB2Span2Cap64p25_10_4_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p25_10_5_valid,leaf_Hlawka330_advB2Span2Cap64p25_10_6_valid⟩,leaf_Hlawka330_advB2Span2Cap64p25_10_7_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p25_10 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,true,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p25_10.orders model_Hlawka330_advB2Span2Cap64p25_10.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p25_10,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p25_10.orders model_Hlawka330_advB2Span2Cap64p25_10.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p25_10.orders model_Hlawka330_advB2Span2Cap64p25_10.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p25_10.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p25_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p25_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p25_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p25_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p25_10_4_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p25_10.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p25_10.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p25_10,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p25_10.signs i (model_Hlawka330_advB2Span2Cap64p25_10.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p25_10 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p25_10,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p25_10 valid_Hlawka330_advB2Span2Cap64p25_10
private def cap_Hlawka330_advB2Span2Cap64p25_11_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(19915681/50000000:ℚ),(863841/4000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p25_11_1_valid : cap_Hlawka330_advB2Span2Cap64p25_11_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p25_11_1) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p25_11_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p25_11_5_valid : cap_Hlawka330_advB2Span2Cap64p25_11_5.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p25_11_5) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p25_11 : ChartReplay 128 67 10 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 745102338768184708373158511057200872295863885630262216141843639175768452032466572370398494020449675035046631355511002527480480554271216611088371700606723824021906831979484248341281971532245302025764706431653568999816829980736116435694312786525390484463748184066455052643051188713311080333766895298441854153793447799162358784382448838935108446547153244943130242669629947812740293131321771969078942320262518421181985129971013945581209508455579992551921095196897441699845063007875331337090741206485412866408795219204846837178746439351128758530880782841233155380835575259843813820182578565943591758363768993205526832954764186586239761779178482886047106433366423503629700761388286115790077671349113037249944407314125974105174749970627069167423787229789196209704611500477547818639134992589700077717262932626599943290744358130525156184482268728541799225314013942361175451809801599521429549769675328325074808297659537353140984589705901603202613368565709882432130388090944524151672930426109061972640688274146966585333132657217576107582923369068563844200115950521456733334999712693753864014685656081721319102961126963070503134526322102915916415941748174946657558079572781593565859108884951375655973941430519494475683098530136485883730128819113291828071701725648884108481617148390119438348281146033465804787213935759088015133627317699522753718343876915289029693165544189185585746880565023397566898932998483428860157259186345825485670638723206356628184516071177691384614300817537404194302565451278909764564806570584842696113292902919473618330120153521669049975295919904082756281711217181978200600682357955125955088568444272775283066255820244195677668458121556703331909144771898496335042603283282895456946987843425709812969817822337600453637576577 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p25_0_0,cap_Hlawka330_advB2Span2Cap64p25_11_1,cap_Hlawka330_advB2Span2Cap64p25_0_3,cap_Hlawka330_advB2Span2Cap64p25_0_4,cap_Hlawka330_advB2Span2Cap64p25_0_1,cap_Hlawka330_advB2Span2Cap64p25_11_5,cap_Hlawka330_advB2Span2Cap64p25_0_2,cap_Hlawka330_advB2Span2Cap64p25_0_5,cap_Hlawka330_advB2Span2Cap64p25_0_6,cap_Hlawka330_advB2Span2Cap64p25_10_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p25_11_0 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 2531065261804522274436152888976987143169926527828049804549019914676741415735689128236025005686512666505021957949904392804178556456648026826131924289320880752854137136430850705514808459564345244721285744373862400688877209587217214599449519624405121 (-2162210770819454073/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p25_11_1 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 1968229129283243789765551224357859688565761186206501816029162732720960279589909979041258237841961781515630744524900318012051241830257351541468311991689629237461118710937067593081471660608635507880366689459467668347371466831134749049084915195609345 (-1096956541248204207117/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p25_11_2 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 2195147963791539119684770344268241037553177542117494495236397199456589940821370671812047484316704562220681648164432753002775249684412839615969755623234325689731739018633241544401240694035461187842411820567226654915597371286496267856965867899986177 (-1067988425766314977491/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p25_11_3 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 1424300724718886374436893031395844017451532993702705564695040212818910092363459977046563535627695965265359787026540236768102139632563913986864561553109606333281581142992557493318198906029775596106162028956796779832381165409581721895967345728852484 (-2201816993578827160077/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p25_11_4 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 2386201371950569788625082953636875285463148361692656728080606061395479548382452426235101431328758956433564922425271799851744070364002907495633046097408942025604432457714998467279471030699474475234918025854437172995303104701296302734118128742121602 (-269870715465458887887/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p25_11_5 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 2042429048747928192291712188201117591701938596619889513870897775088189234514482531892274445648283968438000851892088474649920411891462080405516602343816235202399408740541233490424782723346383600240903817088642746604960731756341779224840782892621953 (-68788331622309968349/15625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p25_11_6 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 1958002452850784735366759861191457077080313167098193548584689244119592964366860149082209736348341296774382032911088981381792157109255112511366798470689215943089007878630534490051033845757547810667759711182851957692073900518799217695442653749932292 (-1097632744145200158993/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p25_11_7 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 1234573938868822593754872062229827671593815245102244839052055927480175921677786691377764987817570280882115812445532806966154262542734662899146991287476040031900852834906744035178385587538385830169209425207377386477505478039976570773456524919804166 (-2199978025035946012071/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p25_11_8 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 1140841529751173683736438723927398211156279244201974935517230217083930372489566866232702741615697668224377926811582237291702688805816883767308948442017183215286379892649325011747975383166437649781676093121554447260723980505802284658806016883626502 (-11030124441357423771/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p25_11_9 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 1944071538119272915324295345939796510475916785724423229988565304077848649504459263630325405005266141247232074955480770520118468971566046463402062870558198775944128725004546925639140694014162964879207703832728004276172174920515168154263016412348549 (-2196413142109986335433/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p25_11_10 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 1215264801652427892884681676148291870505587739743366676554907839704037071167775127823047847650578713102656285334758557080845442305237680142892694423816671404214349092892909276799800206088229226544020856693131910921136846229365491294118319145497092 (-8829665783186665089/2000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p25_11_11 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 1482242670555778460019432504656906450456126396975049353973718935296886347336870700222371262973582542445091536541421864697692948878999386539628311372203053955593119693792567104798891690713606549471618597334548414736339054047703152922919922808590465 (-1093888671665058423/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p25_11_12 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 1838122388871058690337281501559529969426024478800444013354570416438061424423317678286978612133234714211995645461099611656892514881269107770037227751213638380697300705419862231485900538674877139742828409896346551598289331924904255259455100448862468 (-1099193988842394396279/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p25_11_13 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 1126304216410239938973438009048667933895746866533661592742034556207356233735856302959679865384085076891770956826896205543707229400335839296399698958447333079299181227179391091080760171476567144000063627063826779297971863345213319983234342913274118 (-137915240121965125581/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p25_11_14 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 1536570005584490731056094349395899103116786021655076269962166423571940089912545173284420521023459129789395823056071908102214067424460756915868659876807719865087643309996072985081345749586799473139005256428710872949443433591246636288520712243175554 (-272674403078014488939/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p25_11_15 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 2278941723443911756811417019136109538678539243203411735826688773212509528576350569328586566433037190565094174276280145990648865861083139943468572930479888476009750218435243184682456928576749995865673447544838282965273208337583721339909747032531073 (-540404790406270824447/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p25_11_16 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 1359707460532128678939423960746017670564917812982615958084497604657646220967915083843641701890285435548409581384774946905768794247560274467976977409298243677432498748507816041699109566888000464980297129611756717704496397556627626005242170719301892 (-1100865218548793147529/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p25_11_17 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 66258002430529298468246561929517005904878953246143879198551000789093797842300908796362923429745369437671237788306129963462507372167148163111352737130315408070474663747485173876368724711151532276034374662286554948675768051512081863132140337164417 (-2155825132516211052723/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p25_11_18 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 780407166874265942384867031742147020945647366937578705779396342768031901821453729436440647966141388846827034112078405115926703084486703982205720619291450197605327443696913939456568245262830535168683129622083822757719230348798012693040818043130121 (-550642602902193179631/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p25_11 : ChartTree 67 10 :=
  .split 2 false
    (.split 1 false
      (.split 0 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p25_11_0)
        (.split 2 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p25_11_1)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p25_11_2)))
      (.split 1 true
        (.split 2 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p25_11_3)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p25_11_4))
        (.split 2 true
          (.split 0 false
            (.leaf leaf_Hlawka330_advB2Span2Cap64p25_11_5)
            (.split 0 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p25_11_6)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p25_11_7)))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p25_11_8))))
    (.split 1 false
      (.leaf leaf_Hlawka330_advB2Span2Cap64p25_11_9)
      (.split 2 true
        (.split 1 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p25_11_10)
          (.split 0 false
            (.leaf leaf_Hlawka330_advB2Span2Cap64p25_11_11)
            (.split 0 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p25_11_12)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p25_11_13))))
        (.split 1 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p25_11_14)
          (.split 0 true
            (.split 0 false
              (.leaf leaf_Hlawka330_advB2Span2Cap64p25_11_15)
              (.split 2 false
                (.leaf leaf_Hlawka330_advB2Span2Cap64p25_11_16)
                (.leaf leaf_Hlawka330_advB2Span2Cap64p25_11_17)))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p25_11_18)))))

private theorem support_Hlawka330_advB2Span2Cap64p25_11 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p25_11.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p25_11_0_valid : leaf_Hlawka330_advB2Span2Cap64p25_11_0.Valid model_Hlawka330_advB2Span2Cap64p25_11 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_11) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p25_11_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p25_11_1_valid : leaf_Hlawka330_advB2Span2Cap64p25_11_1.Valid model_Hlawka330_advB2Span2Cap64p25_11 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p25_11_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p25_11_2_valid : leaf_Hlawka330_advB2Span2Cap64p25_11_2.Valid model_Hlawka330_advB2Span2Cap64p25_11 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p25_11_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p25_11_3_valid : leaf_Hlawka330_advB2Span2Cap64p25_11_3.Valid model_Hlawka330_advB2Span2Cap64p25_11 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p25_11_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p25_11_4_valid : leaf_Hlawka330_advB2Span2Cap64p25_11_4.Valid model_Hlawka330_advB2Span2Cap64p25_11 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p25_11_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p25_11_5_valid : leaf_Hlawka330_advB2Span2Cap64p25_11_5.Valid model_Hlawka330_advB2Span2Cap64p25_11 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_11) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p25_11_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p25_11_6_valid : leaf_Hlawka330_advB2Span2Cap64p25_11_6.Valid model_Hlawka330_advB2Span2Cap64p25_11 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_11) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p25_11_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p25_11_7_valid : leaf_Hlawka330_advB2Span2Cap64p25_11_7.Valid model_Hlawka330_advB2Span2Cap64p25_11 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_11) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p25_11_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p25_11_8_valid : leaf_Hlawka330_advB2Span2Cap64p25_11_8.Valid model_Hlawka330_advB2Span2Cap64p25_11 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p25_11_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p25_11_9_valid : leaf_Hlawka330_advB2Span2Cap64p25_11_9.Valid model_Hlawka330_advB2Span2Cap64p25_11 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_11) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p25_11_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p25_11_10_valid : leaf_Hlawka330_advB2Span2Cap64p25_11_10.Valid model_Hlawka330_advB2Span2Cap64p25_11 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p25_11_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p25_11_11_valid : leaf_Hlawka330_advB2Span2Cap64p25_11_11.Valid model_Hlawka330_advB2Span2Cap64p25_11 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_11) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p25_11_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p25_11_12_valid : leaf_Hlawka330_advB2Span2Cap64p25_11_12.Valid model_Hlawka330_advB2Span2Cap64p25_11 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_11) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p25_11_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p25_11_13_valid : leaf_Hlawka330_advB2Span2Cap64p25_11_13.Valid model_Hlawka330_advB2Span2Cap64p25_11 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_11) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p25_11_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p25_11_14_valid : leaf_Hlawka330_advB2Span2Cap64p25_11_14.Valid model_Hlawka330_advB2Span2Cap64p25_11 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p25_11_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p25_11_15_valid : leaf_Hlawka330_advB2Span2Cap64p25_11_15.Valid model_Hlawka330_advB2Span2Cap64p25_11 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_11) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p25_11_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p25_11_16_valid : leaf_Hlawka330_advB2Span2Cap64p25_11_16.Valid model_Hlawka330_advB2Span2Cap64p25_11 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_11) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p25_11_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p25_11_17_valid : leaf_Hlawka330_advB2Span2Cap64p25_11_17.Valid model_Hlawka330_advB2Span2Cap64p25_11 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_11) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p25_11_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p25_11_18_valid : leaf_Hlawka330_advB2Span2Cap64p25_11_18.Valid model_Hlawka330_advB2Span2Cap64p25_11 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_11) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p25_11_18 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p25_11 : tree_Hlawka330_advB2Span2Cap64p25_11.Valid model_Hlawka330_advB2Span2Cap64p25_11 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p25_11_0_valid,⟨leaf_Hlawka330_advB2Span2Cap64p25_11_1_valid,leaf_Hlawka330_advB2Span2Cap64p25_11_2_valid⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p25_11_3_valid,leaf_Hlawka330_advB2Span2Cap64p25_11_4_valid⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p25_11_5_valid,⟨leaf_Hlawka330_advB2Span2Cap64p25_11_6_valid,leaf_Hlawka330_advB2Span2Cap64p25_11_7_valid⟩⟩,leaf_Hlawka330_advB2Span2Cap64p25_11_8_valid⟩⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p25_11_9_valid,⟨⟨leaf_Hlawka330_advB2Span2Cap64p25_11_10_valid,⟨leaf_Hlawka330_advB2Span2Cap64p25_11_11_valid,⟨leaf_Hlawka330_advB2Span2Cap64p25_11_12_valid,leaf_Hlawka330_advB2Span2Cap64p25_11_13_valid⟩⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p25_11_14_valid,⟨⟨leaf_Hlawka330_advB2Span2Cap64p25_11_15_valid,⟨leaf_Hlawka330_advB2Span2Cap64p25_11_16_valid,leaf_Hlawka330_advB2Span2Cap64p25_11_17_valid⟩⟩,leaf_Hlawka330_advB2Span2Cap64p25_11_18_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p25_11 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p25_11.orders model_Hlawka330_advB2Span2Cap64p25_11.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p25_11,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p25_11.orders model_Hlawka330_advB2Span2Cap64p25_11.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p25_11.orders model_Hlawka330_advB2Span2Cap64p25_11.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p25_11.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p25_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p25_11_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p25_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p25_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p25_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p25_11_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p25_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p25_0_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p25_0_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p25_10_4_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p25_11.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p25_11.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p25_11,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p25_11.signs i (model_Hlawka330_advB2Span2Cap64p25_11.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p25_11 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p25_11,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p25_11 valid_Hlawka330_advB2Span2Cap64p25_11

private def model_Hlawka330_advB2Span2Cap64p25_12 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,true,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p25_12_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 14 135624133588785527659893774215044549211020379615761209412146231598115900614891287034054977511237225372457859853749513904117874405566513418499010871902558145404660288359819639251470209842914946624759450066451214618625 (-9859000278670049207/2500000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p25_12 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p25_12_0

private theorem support_Hlawka330_advB2Span2Cap64p25_12 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p25_12.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p25_12_0_valid : leaf_Hlawka330_advB2Span2Cap64p25_12_0.Valid model_Hlawka330_advB2Span2Cap64p25_12 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_12) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p25_12_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p25_12 : tree_Hlawka330_advB2Span2Cap64p25_12.Valid model_Hlawka330_advB2Span2Cap64p25_12 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p25_12_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p25_12 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,true,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p25_12.orders model_Hlawka330_advB2Span2Cap64p25_12.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p25_12,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p25_12.orders model_Hlawka330_advB2Span2Cap64p25_12.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p25_12.orders model_Hlawka330_advB2Span2Cap64p25_12.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p25_12.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p25_12.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p25_12.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p25_12,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p25_12.signs i (model_Hlawka330_advB2Span2Cap64p25_12.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p25_12 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p25_12,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p25_12 valid_Hlawka330_advB2Span2Cap64p25_12

private def model_Hlawka330_advB2Span2Cap64p25_13 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p25_13_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 14 135624133588785527659893774215044549211020379615761209412146231598115900614891287034054977511237225372457859853749513904117874405566513418499010871902558145404660288359819639251470209842914946624759450066451214618625 (-9859000278670049207/2500000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p25_13 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p25_13_0

private theorem support_Hlawka330_advB2Span2Cap64p25_13 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p25_13.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p25_13_0_valid : leaf_Hlawka330_advB2Span2Cap64p25_13_0.Valid model_Hlawka330_advB2Span2Cap64p25_13 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p25_13) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p25_13_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p25_13 : tree_Hlawka330_advB2Span2Cap64p25_13.Valid model_Hlawka330_advB2Span2Cap64p25_13 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p25_13_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p25_13 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p25_13.orders model_Hlawka330_advB2Span2Cap64p25_13.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p25_13,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p25_13.orders model_Hlawka330_advB2Span2Cap64p25_13.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p25_13.orders model_Hlawka330_advB2Span2Cap64p25_13.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p25_13.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p25_13.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p25_13.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p25_13,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p25_13.signs i (model_Hlawka330_advB2Span2Cap64p25_13.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p25_13 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p25_13,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p25_13 valid_Hlawka330_advB2Span2Cap64p25_13
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (17/5 : ℝ)≤p) (hb : p≤(69/20 : ℝ))
    (i : Fin 14) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 14 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]]]
    let S : Fin 14 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,true],![false,true,true]],![![true,true,true],![false,true,true],![false,false,true]],![![true,true,true],![false,true,true],![false,true,false]],![![true,true,true],![false,true,true],![false,false,false]],![![true,true,true],![false,true,false],![false,true,true]],![![true,true,true],![false,true,false],![false,true,false]],![![true,true,true],![false,true,false],![false,true,true]],![![true,true,true],![false,true,false],![false,false,true]],![![true,true,true],![false,true,false],![false,true,false]],![![true,true,true],![false,true,false],![false,false,false]],![![true,true,true],![false,true,false],![false,true,true]],![![true,true,true],![false,true,false],![false,true,false]],![![true,true,true],![false,true,false],![false,false,true]],![![true,true,true],![false,true,false],![false,false,false]]]
    OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p25_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p25_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p25_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p25_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p25_4 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p25_5 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p25_6 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p25_7 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p25_8 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p25_9 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p25_10 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p25_11 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p25_12 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p25_13 p ha hb X h

#print axioms solution
