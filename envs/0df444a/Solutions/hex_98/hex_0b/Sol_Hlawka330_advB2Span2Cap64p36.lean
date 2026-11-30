-- Prove2me | solution 1 for Hlawka330.advB2Span2Cap64p36
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:17:57.199123+00:00
-- url     : https://prove2.me/submissions/fed8ec7e-83fa-4e68-875f-4fe3eab32596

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
private def cap_Hlawka330_advB2Span2Cap64p36_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5395607/100000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p36_0_0_valid : cap_Hlawka330_advB2Span2Cap64p36_0_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p36_0_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p36_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(19915681/50000000:ℚ),(1268841/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p36_0_1_valid : cap_Hlawka330_advB2Span2Cap64p36_0_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p36_0_1) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p36_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(1268841/25000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p36_0_2_valid : cap_Hlawka330_advB2Span2Cap64p36_0_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p36_0_2) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p36_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3355939925491/5000000000000:ℚ),(38116687/100000000:ℚ),(38116687/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p36_0_3_valid : cap_Hlawka330_advB2Span2Cap64p36_0_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p36_0_3) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p36_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(863841/4000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p36_0_4_valid : cap_Hlawka330_advB2Span2Cap64p36_0_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p36_0_4) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p36_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p36_0_5_valid : cap_Hlawka330_advB2Span2Cap64p36_0_5.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p36_0_5) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p36_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5395607/100000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p36_0_6_valid : cap_Hlawka330_advB2Span2Cap64p36_0_6.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p36_0_6) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p36_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p36_0_7_valid : cap_Hlawka330_advB2Span2Cap64p36_0_7.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p36_0_7) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p36_0_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(19915681/50000000:ℚ),(863841/4000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p36_0_8_valid : cap_Hlawka330_advB2Span2Cap64p36_0_8.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p36_0_8) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p36_0 : ChartReplay 128 89 9 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 552608957837471048867010336169423933385828781090919544878033092467683160790570200130299955627272781427114561551490325199012834096985482008297147350042992166024981614801708003657837807149744573243111553612115808000099496808062078089817040079553153841750045531126418859915615739432475794287825654512083170542440263224640738124513806062260478368565896510888605321780423975962769266156548698501343482983809284495667166048489851791017304073689981304025817076931428236618619411327890054732212047495369520596056286080578697245028008623878963420211906530277211458421011862057516780791281540000388737640583977094127989943607569317858352469186655601427105977080385766603591140262099645529565868017471109560797277393112648784299275816423219305821769219701170669543082727408950452312916710156631716746274858432706511635381931945648706274444580159890955890863304664731831415154097321619380319626420926828045985281811836540660476292699404474274784041636768143200997498911726602900496873486086209167959433831203928093300644459177050995271407612144619270001657206149293372354607975293128622743677556764799321508641470110607261796543635786877754510569054406267684295284851329398084529052716877697625092212280032953572758286751634779994672358743010913787868905758136772013954074395496312006036662691177353121831284536956782702951090697570305329763326325953908034124870578942654220838780143832954375198079945499555413557039106731243623192488156704336761424646718762475606380412586690195891849738836083635918029508402612393655768569999842938380210591600538890281891944926270781182642655252476917159505061989003502499876228727545650366930733419727163311899098587712836865428479898544412190217312109550427832799729417962648836676368305795902928830225860594789989982927944108325684720484448619076383885872735382536436877161210165140881356348138729509325714643262240119733958266206750694313782299418058044210273499834399505302786120881350941141870039043592137475728311658145112697202729116799560372224051232787195081141996456797464098888536812462067419323917983733198742669303242559495124229772884045767825351449103600550331521915923410269616255192366646928313294291528492520621356099410946219828218065979668648771514614865793816832095791151516369015260920662635985328461274353051766955061899495473023231234007028995125538578891 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p36_0_0,cap_Hlawka330_advB2Span2Cap64p36_0_1,cap_Hlawka330_advB2Span2Cap64p36_0_2,cap_Hlawka330_advB2Span2Cap64p36_0_3,cap_Hlawka330_advB2Span2Cap64p36_0_4,cap_Hlawka330_advB2Span2Cap64p36_0_5,cap_Hlawka330_advB2Span2Cap64p36_0_6,cap_Hlawka330_advB2Span2Cap64p36_0_7,cap_Hlawka330_advB2Span2Cap64p36_0_8]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p36_0_0 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 341451333959951300030440496717963480001806239999442782716006190139507650455690409653529657119906379227653357341780007428110035812618965029846109987036317377602412083737820637231353199690108294419614859226583645106402949067898269872639302071419136 (-2152993659237762714927/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_0_1 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 1612230689054741232797572428208808836252444340525029467074084011412693051951968208906743590270983050604466516813598559761237443055562621138488955884532741896841722897633570647949372954011517793096889821373649566086886814866643605620504968809488514 (-136964545810529159379/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_0_2 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 373170974429435367459008386665327772874945975846094480166372054565944770262991422825765132558572316602839340802588846104580823184369806553171075094178847049731156010246482878693935658631868277935330979048595362242305515611531127141787003896860929 (-2168305887904454423241/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_0_3 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 2004121019314788682755796253286515672879830902493468927108380768166378821410460668207306567918124665699872760398217759861117296320357346369264343601758060364355546462371795139091163510877524514563171152024563741395203554830796839711236420784533634 (-432936043226178598557/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_0_4 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 1270065148954972936116985730338051255682967168196587583452200521748270188996898422385285899296978566220518143596902328732202747568752144242683792758412129149472986872065195183704381480797419184748185336503520486634582699558786765055074184729833602 (-8659017914469849/2000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_0_5 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 610793248402140265746001589021283163498547250340242956059096928748904714200095642219728793400634462253583644351228927453384974631179432878916555887327153880522751872960734212808606737563448903619599532826850696243144686080242037385505471776203009 (-1092267199633721099811/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_0_6 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 939966032144785181008026816661484308801058789976408942900453081778856668742438086596828963463817294840708612536810540969256806985014509555082432849414287037322257115991394925442716165039033436377341395866527725064213156702356348204768289536864386 (-1097776745240763269427/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_0_7 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 463873239832105874638078849839332108012091848330515827697155287359492569718266803456671440126038083027401071142306567127445111278980867807440222452987901027814253236513133100424088248069081960587136128844996626591020445916286032555606621305393409 (-542100402413137585737/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_0_8 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 367559058876226039121808925769575236444312783215575749403626654830444121110571322202647444525300783205768214022128878691446601492737102984301603511801900197412245220520870634225435450879004256562294416590272462625329063244790587965032601618190593 (-1102820105322169340331/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_0_9 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 3118877874965377102617083668955012246481346786399141711825476535278525947269635368540293115369154376947643744078296232248708559236647181624400663290979650401621844521885256288056028943172073620976364751558033332033117385477767785710774216572330114 (-213943380392918103/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_0_10 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 2038913390232055171249653886345580208562473142516322711778947396983153452572067461708911744901397521902798919974875577815856210100562444511464166611759028751525478906440061479549008202347446951715532936161870029862716724211924849596996652325212290 (-1374667749756290823/312500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_0_11 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 2110370151071688165229633439750165853566893170294204978851727831090592059931558469912428643958277478737458397635743013454157552874042801684298926422110386680282472694210999581644224898692220860194759436150161229471264059931451513559655503549395205 (-11031616010027247789/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_0_12 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 2037582209710097854587437287722713239661350853224036150509743415009731645685646611755938039647604799629589340846292364731887886526367864685643424289218136052843529046623810663006283449743417961085682279622967848344246853124761017556704514919157889 (-214809115472909451/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_0_13 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 2889590540892978076016058442574600947466297634474970542823219085577581231835674538401957838395162806603355340246460474240253004978495420470245330325322487461075601577802655850640082989183089798855258246800892326171838973512160969789751898450362627 (-134213022183575911053/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_0_14 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 2800928375343592905436978147120558741789240467975650734661809104451960340402700778451913970441615438596843606868338775323767092272397097962752574659522412596490915120709742304737034923373660856907742549027479660341742321579517173970906810445922563 (-2128608416458476393087/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_0_15 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 923989677939055861996874596168150574176585431251057079205267136874688062288649169647695055053111791614182523582444220197626910726860450978031082452596179184230429077615357759059911505850991526453821744732970279296686205265696174259436951292010625 (-544811861242681271397/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_0_16 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 1940436584657686970345880224330559566869403507398744284440752145095678885104332384642858915528216068134177354163672591625756657334640148880587069683137275878272686119400042821136231673381634245442741865070862972378104480011042218078928327655465219 (-550970336132797988097/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_0_17 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 1337189289276047767337402449034848462285058735499045007780745922764303908872094878778698303762660751220627600759452992513541659415346570637069199184748379240838960124950379361899244698647619882601648222528781372805692899788881797484031882110435587 (-544752651499699821009/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_0_18 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 2370434669495505384689156692207164769804456195131052224071557382847147405872890086825945297812879620348064360671863966711795783050423403230790443134229726121505815962626536315000909846151696507448331386973495474180228134770744196767041301409419393 (-106469878654053489321/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_0_19 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 999629628051929332449463076583288746854738437319922941938905660210112870194447795440469500488989802598289547802288050800478287864034960413577147314542994040550495653804096074191824513513294273960062630237754913503080841138615964694876508642541827 (-11017076926552258593/2500000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p36_0 : ChartTree 89 9 :=
  .split 0 true
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p36_0_0)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p36_0_1))
        (.split 2 false
          (.split 2 true
            (.split 1 false
              (.leaf leaf_Hlawka330_advB2Span2Cap64p36_0_2)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p36_0_3))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p36_0_4))
          (.split 2 true
            (.split 1 false
              (.leaf leaf_Hlawka330_advB2Span2Cap64p36_0_5)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p36_0_6))
            (.split 1 false
              (.leaf leaf_Hlawka330_advB2Span2Cap64p36_0_7)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p36_0_8)))))
      (.split 2 true
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p36_0_9)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p36_0_10))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p36_0_11)))
    (.split 2 false
      (.split 0 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p36_0_12)
        (.split 2 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p36_0_13)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p36_0_14)))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p36_0_15)
        (.split 2 true
          (.split 1 true
            (.split 1 false
              (.leaf leaf_Hlawka330_advB2Span2Cap64p36_0_16)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p36_0_17))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p36_0_18))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p36_0_19))))

private theorem support_Hlawka330_advB2Span2Cap64p36_0 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p36_0.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p36_0_0_valid : leaf_Hlawka330_advB2Span2Cap64p36_0_0.Valid model_Hlawka330_advB2Span2Cap64p36_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p36_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_0_1_valid : leaf_Hlawka330_advB2Span2Cap64p36_0_1.Valid model_Hlawka330_advB2Span2Cap64p36_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p36_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_0_2_valid : leaf_Hlawka330_advB2Span2Cap64p36_0_2.Valid model_Hlawka330_advB2Span2Cap64p36_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p36_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_0_3_valid : leaf_Hlawka330_advB2Span2Cap64p36_0_3.Valid model_Hlawka330_advB2Span2Cap64p36_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p36_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_0_4_valid : leaf_Hlawka330_advB2Span2Cap64p36_0_4.Valid model_Hlawka330_advB2Span2Cap64p36_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p36_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_0_5_valid : leaf_Hlawka330_advB2Span2Cap64p36_0_5.Valid model_Hlawka330_advB2Span2Cap64p36_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p36_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_0_6_valid : leaf_Hlawka330_advB2Span2Cap64p36_0_6.Valid model_Hlawka330_advB2Span2Cap64p36_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p36_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_0_7_valid : leaf_Hlawka330_advB2Span2Cap64p36_0_7.Valid model_Hlawka330_advB2Span2Cap64p36_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p36_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_0_8_valid : leaf_Hlawka330_advB2Span2Cap64p36_0_8.Valid model_Hlawka330_advB2Span2Cap64p36_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p36_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_0_9_valid : leaf_Hlawka330_advB2Span2Cap64p36_0_9.Valid model_Hlawka330_advB2Span2Cap64p36_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p36_0_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_0_10_valid : leaf_Hlawka330_advB2Span2Cap64p36_0_10.Valid model_Hlawka330_advB2Span2Cap64p36_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p36_0_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_0_11_valid : leaf_Hlawka330_advB2Span2Cap64p36_0_11.Valid model_Hlawka330_advB2Span2Cap64p36_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p36_0_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_0_12_valid : leaf_Hlawka330_advB2Span2Cap64p36_0_12.Valid model_Hlawka330_advB2Span2Cap64p36_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p36_0_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_0_13_valid : leaf_Hlawka330_advB2Span2Cap64p36_0_13.Valid model_Hlawka330_advB2Span2Cap64p36_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false false).bisect 0 false true).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p36_0_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_0_14_valid : leaf_Hlawka330_advB2Span2Cap64p36_0_14.Valid model_Hlawka330_advB2Span2Cap64p36_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false false).bisect 0 false true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p36_0_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_0_15_valid : leaf_Hlawka330_advB2Span2Cap64p36_0_15.Valid model_Hlawka330_advB2Span2Cap64p36_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p36_0_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_0_16_valid : leaf_Hlawka330_advB2Span2Cap64p36_0_16.Valid model_Hlawka330_advB2Span2Cap64p36_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p36_0_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_0_17_valid : leaf_Hlawka330_advB2Span2Cap64p36_0_17.Valid model_Hlawka330_advB2Span2Cap64p36_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p36_0_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_0_18_valid : leaf_Hlawka330_advB2Span2Cap64p36_0_18.Valid model_Hlawka330_advB2Span2Cap64p36_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p36_0_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_0_19_valid : leaf_Hlawka330_advB2Span2Cap64p36_0_19.Valid model_Hlawka330_advB2Span2Cap64p36_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p36_0_19 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p36_0 : tree_Hlawka330_advB2Span2Cap64p36_0.Valid model_Hlawka330_advB2Span2Cap64p36_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p36_0_0_valid,leaf_Hlawka330_advB2Span2Cap64p36_0_1_valid⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p36_0_2_valid,leaf_Hlawka330_advB2Span2Cap64p36_0_3_valid⟩,leaf_Hlawka330_advB2Span2Cap64p36_0_4_valid⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p36_0_5_valid,leaf_Hlawka330_advB2Span2Cap64p36_0_6_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p36_0_7_valid,leaf_Hlawka330_advB2Span2Cap64p36_0_8_valid⟩⟩⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p36_0_9_valid,leaf_Hlawka330_advB2Span2Cap64p36_0_10_valid⟩,leaf_Hlawka330_advB2Span2Cap64p36_0_11_valid⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p36_0_12_valid,⟨leaf_Hlawka330_advB2Span2Cap64p36_0_13_valid,leaf_Hlawka330_advB2Span2Cap64p36_0_14_valid⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p36_0_15_valid,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p36_0_16_valid,leaf_Hlawka330_advB2Span2Cap64p36_0_17_valid⟩,leaf_Hlawka330_advB2Span2Cap64p36_0_18_valid⟩,leaf_Hlawka330_advB2Span2Cap64p36_0_19_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p36_0 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p36_0.orders model_Hlawka330_advB2Span2Cap64p36_0.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p36_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p36_0.orders model_Hlawka330_advB2Span2Cap64p36_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p36_0.orders model_Hlawka330_advB2Span2Cap64p36_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p36_0.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_7_valid
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_8_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p36_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p36_0.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p36_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p36_0.signs i (model_Hlawka330_advB2Span2Cap64p36_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p36_0 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p36_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p36_0 valid_Hlawka330_advB2Span2Cap64p36_0
private def model_Hlawka330_advB2Span2Cap64p36_1 : ChartReplay 128 29 6 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 1580966233824787205785886676822913210851306963363743205183459524736763717071153380542808567021508751532569012160170253999513312351150984299496305345540698428426299449540583504313822679195242974936208734575585544326175478907528954123928100927067104003478437473595345548603030367953226923961828660307604197147395071237655993792963357922286658095759103188312987758604558301564731594125268134900058619097000132204076849511754646939322655668330033295016261059335303171066846063163682724846170516440597629911887758725338315560331301560657664049557101381297576237093053533578856633113462484158500881408241219966104728300928493561000784405256455197428133800258326294469779892780744787397335482803898022800553218789781292391709238533152496353842681392736668309 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p36_0_0,cap_Hlawka330_advB2Span2Cap64p36_0_7,cap_Hlawka330_advB2Span2Cap64p36_0_1,cap_Hlawka330_advB2Span2Cap64p36_0_2,cap_Hlawka330_advB2Span2Cap64p36_0_8,cap_Hlawka330_advB2Span2Cap64p36_0_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p36_1_0 : ReplayLeaf 29 6 := (decodeReplayLeaf 16 419728145170920272403030337592643507836023720478093361299732202449607399420992705310925452149171470633267156065915034030674566448778533606086737329834324922582827569355656737588265280083145520031979717299748523778907897492136405124057888736444672 (-1079946967854764277237/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_1_1 : ReplayLeaf 29 6 := (decodeReplayLeaf 16 431466793876034787577017903913561306071418580913163185268712311828260876321786079728278577479249582349615731243211447120910133959868140826024613781808144534787142204839297902470378317264173701049421810084535176527379862501645947093630306887532802 (-218677804383133536873/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_1_2 : ReplayLeaf 29 6 := (decodeReplayLeaf 16 3219839401511660260124892064958013217096993811331470714269849126876251498150910176092507514396938551439399417895840313445166883871884663836411774893361104461968926165971764702060084029335126827877574719398746311940079691590655024027857755319828610 (-1339822822208289/312500000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_1_3 : ReplayLeaf 29 6 := (decodeReplayLeaf 16 3568516023282753188731517561184227581656820988557935917942604970234317828155852481823005425538450309669168344631441413627715145552469214598463087423237359769545609937399500432162265398653069933384187688770567511411427318987058128837676606656745602 (-5293900497691017/1250000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_1_4 : ReplayLeaf 29 6 := (decodeReplayLeaf 16 2034159538739245641405029437417926075460687002316723068497990946040778180141751454933619969098086116432475753603070487404920062449268669300295136932531286280111791249007682321579581613351564735057394471331836022283826470022436391253986320335818882 (-13764999924434511381/3125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_1_5 : ReplayLeaf 29 6 := (decodeReplayLeaf 16 1957730106136292130823068140961924028588199624429944937935763397665421462858058746172511128857903501477147622874121497598872412799180620587096707917209316038734635021380653278182579611974156698189047331695567823956262444516120329326512258804764933 (-220764256355658762813/50000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p36_1 : ChartTree 29 6 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p36_1_0)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p36_1_1))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p36_1_2))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p36_1_3)
        (.leaf leaf_Hlawka330_advB2Span2Cap64p36_1_4)))
    (.leaf leaf_Hlawka330_advB2Span2Cap64p36_1_5)

private theorem support_Hlawka330_advB2Span2Cap64p36_1 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p36_1.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p36_1_0_valid : leaf_Hlawka330_advB2Span2Cap64p36_1_0.Valid model_Hlawka330_advB2Span2Cap64p36_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p36_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_1_1_valid : leaf_Hlawka330_advB2Span2Cap64p36_1_1.Valid model_Hlawka330_advB2Span2Cap64p36_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p36_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_1_2_valid : leaf_Hlawka330_advB2Span2Cap64p36_1_2.Valid model_Hlawka330_advB2Span2Cap64p36_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p36_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_1_3_valid : leaf_Hlawka330_advB2Span2Cap64p36_1_3.Valid model_Hlawka330_advB2Span2Cap64p36_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p36_1_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_1_4_valid : leaf_Hlawka330_advB2Span2Cap64p36_1_4.Valid model_Hlawka330_advB2Span2Cap64p36_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p36_1_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_1_5_valid : leaf_Hlawka330_advB2Span2Cap64p36_1_5.Valid model_Hlawka330_advB2Span2Cap64p36_1 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_1) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p36_1_5 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p36_1 : tree_Hlawka330_advB2Span2Cap64p36_1.Valid model_Hlawka330_advB2Span2Cap64p36_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p36_1_0_valid,leaf_Hlawka330_advB2Span2Cap64p36_1_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p36_1_2_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p36_1_3_valid,leaf_Hlawka330_advB2Span2Cap64p36_1_4_valid⟩⟩,leaf_Hlawka330_advB2Span2Cap64p36_1_5_valid⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p36_1 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p36_1.orders model_Hlawka330_advB2Span2Cap64p36_1.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p36_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p36_1.orders model_Hlawka330_advB2Span2Cap64p36_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p36_1.orders model_Hlawka330_advB2Span2Cap64p36_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p36_1.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_7_valid
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_8_valid
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_4_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p36_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p36_1.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p36_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p36_1.signs i (model_Hlawka330_advB2Span2Cap64p36_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p36_1 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p36_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p36_1 valid_Hlawka330_advB2Span2Cap64p36_1
private def model_Hlawka330_advB2Span2Cap64p36_2 : ChartReplay 128 44 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 16402578014077366780003416755752145717372216614896942438138508899715864247855945465741175022411024961514242939371096087855801579659739093066370461953601009796883069760071434083259498835117920968025037338074543940950181393699104803368638870153148302961449271189885273065289561606572021392855471118058352693374836611284422241093533224314810654953577808723857901300292810903585344227961195818516448610701502046851080812947995761783927385961048495579729913023701913955508899766928863171403431474304866930651219693722543589525936409177084226443857451538414845669742219244615435671505766558731292706584483866126820712018605559380172892767105474353213644640699428460011910729523440418768324027380843916554811297518564166610010379272261202013044212676705232210745275796122386285521227179862780885729390162121556187980855780456397683983266545056551165306723276228815966283747360903069835661759793283539505710863013278360819569401579954243269432652660312003075380580192918031927872201306367741146069629957796038056756441298902263412834425440254309736267399431443942908303577805015517960385538450219216465555022454620380996892156370618349460610138033 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p36_0_0,cap_Hlawka330_advB2Span2Cap64p36_0_1,cap_Hlawka330_advB2Span2Cap64p36_0_5,cap_Hlawka330_advB2Span2Cap64p36_0_2,cap_Hlawka330_advB2Span2Cap64p36_0_4,cap_Hlawka330_advB2Span2Cap64p36_0_6,cap_Hlawka330_advB2Span2Cap64p36_0_7,cap_Hlawka330_advB2Span2Cap64p36_0_3]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p36_2_0 : ReplayLeaf 44 8 := (decodeReplayLeaf 16 514140301056752349214550296402474334258498148255575714514583187611916040429013602022527173499309916030071843311718395930356209520296840608842850388814988538447143783265473819149071358600986818587404588758976200486641831859939943414194134229102720 (-537412891612523593491/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_2_1 : ReplayLeaf 44 8 := (decodeReplayLeaf 16 1723400450806066866091356750334633000140716209012478371440354851453813777298170489872853303040833012105482742507200763874909921248178066180907195863061984862268117933166708605052991016309673364124409514816795427954025319222124381988252647310065794 (-85910543928574764063/20000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_2_2 : ReplayLeaf 44 8 := (decodeReplayLeaf 16 1553135906035039297138887420447233112639367198311456703860678502219935056297261817784702038363198986237972704864398465953137995251750296722012583805263947058880108432881529611813074237353636817971276911273635795323589857466540904842357882358329474 (-270727296290745056607/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_2_3 : ReplayLeaf 44 8 := (decodeReplayLeaf 16 2477152828345736625215786691962643654616900555926542282161657510488012968503657498044237775729843698439544558261172166188786257566585763451411077984720240534824575214502414016069429647170582903561028948426519658734078390711567401048635695872716930 (-2183148689529160523847/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_2_4 : ReplayLeaf 44 8 := (decodeReplayLeaf 16 2389969060574460839275491572943952696568735782960110734377096216758315277483758640655906332102188090423355554860074221161310872873553376495251511211666090227598639961760774604225147103735928493973079046805210761654374257819573645197798823663628550 (-220762725705387246789/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_2_5 : ReplayLeaf 44 8 := (decodeReplayLeaf 16 3531417222638857093873960933374314497574270831910420844566461596846241015984553230967301085641875121720930804158058355307401822281871363567375004602409490539349992218107970476246705573110652472055358291916600815779984018922714417904752565064462466 (-1078796165716091384919/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_2_6 : ReplayLeaf 44 8 := (decodeReplayLeaf 16 2457187230317811937043693742162362273982044055867408718704108088756391273417329400146974216057982555224845741217457672984473922313146300585423080820420357405241619039264128501929240780472150114245078691483475662086002470502715344556350186416701959 (-4244066321728299/1000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_2_7 : ReplayLeaf 44 8 := (decodeReplayLeaf 16 2123466964919668917468578600472758995018498031035256886298651384617608132555433278638586462695139238759112023235663721148110327545555378497094084469599464384870651112483622182905337883752394734080703229133875124825893820439662272287879128796594438 (-2203564894911669977193/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_2_8 : ReplayLeaf 44 8 := (decodeReplayLeaf 16 906180375125294959648591977340048010164251506368105041399280198210802451378460339963003353410711664445233149781953466388519532565296421302142558246655911094770841393912977097920234322658286033914270402644095325917161105122462789185623388665086471 (-217134914585892190509/50000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p36_2 : ChartTree 44 8 :=
  .split 1 false
    (.split 0 true
      (.split 1 true
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p36_2_0)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p36_2_1))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p36_2_2))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p36_2_3))
    (.split 1 true
      (.leaf leaf_Hlawka330_advB2Span2Cap64p36_2_4)
      (.split 2 false
        (.split 2 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p36_2_5)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p36_2_6))
        (.split 2 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p36_2_7)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p36_2_8))))

private theorem support_Hlawka330_advB2Span2Cap64p36_2 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p36_2.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p36_2_0_valid : leaf_Hlawka330_advB2Span2Cap64p36_2_0.Valid model_Hlawka330_advB2Span2Cap64p36_2 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p36_2_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_2_1_valid : leaf_Hlawka330_advB2Span2Cap64p36_2_1.Valid model_Hlawka330_advB2Span2Cap64p36_2 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p36_2_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_2_2_valid : leaf_Hlawka330_advB2Span2Cap64p36_2_2.Valid model_Hlawka330_advB2Span2Cap64p36_2 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p36_2_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_2_3_valid : leaf_Hlawka330_advB2Span2Cap64p36_2_3.Valid model_Hlawka330_advB2Span2Cap64p36_2 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_2) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p36_2_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_2_4_valid : leaf_Hlawka330_advB2Span2Cap64p36_2_4.Valid model_Hlawka330_advB2Span2Cap64p36_2 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_2) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p36_2_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_2_5_valid : leaf_Hlawka330_advB2Span2Cap64p36_2_5.Valid model_Hlawka330_advB2Span2Cap64p36_2 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p36_2_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_2_6_valid : leaf_Hlawka330_advB2Span2Cap64p36_2_6.Valid model_Hlawka330_advB2Span2Cap64p36_2 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p36_2_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_2_7_valid : leaf_Hlawka330_advB2Span2Cap64p36_2_7.Valid model_Hlawka330_advB2Span2Cap64p36_2 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p36_2_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_2_8_valid : leaf_Hlawka330_advB2Span2Cap64p36_2_8.Valid model_Hlawka330_advB2Span2Cap64p36_2 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p36_2_8 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p36_2 : tree_Hlawka330_advB2Span2Cap64p36_2.Valid model_Hlawka330_advB2Span2Cap64p36_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p36_2_0_valid,leaf_Hlawka330_advB2Span2Cap64p36_2_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p36_2_2_valid⟩,leaf_Hlawka330_advB2Span2Cap64p36_2_3_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p36_2_4_valid,⟨⟨leaf_Hlawka330_advB2Span2Cap64p36_2_5_valid,leaf_Hlawka330_advB2Span2Cap64p36_2_6_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p36_2_7_valid,leaf_Hlawka330_advB2Span2Cap64p36_2_8_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p36_2 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p36_2.orders model_Hlawka330_advB2Span2Cap64p36_2.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p36_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p36_2.orders model_Hlawka330_advB2Span2Cap64p36_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p36_2.orders model_Hlawka330_advB2Span2Cap64p36_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p36_2.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_7_valid
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_3_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p36_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p36_2.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p36_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p36_2.signs i (model_Hlawka330_advB2Span2Cap64p36_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p36_2 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p36_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p36_2 valid_Hlawka330_advB2Span2Cap64p36_2
private def model_Hlawka330_advB2Span2Cap64p36_3 : ChartReplay 128 21 6 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 700038041465754251837396505040331878525759198436192106265773746254487091899797800839297951153163421276144350220081938886588919080894403858402487092487610903393074618026428493759719938497573773329348154481078905837008084399132772731132262408111913697375277817200468014402757747640995334888203014499991192915091326647852573621667608802911613268563738837195565299429305859821118059382397600430167197795008755181969425435617555329337813824784415785606112568261814278041730860624450116869433155775673735652359110683784449474605545223702624720637448 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p36_0_0,cap_Hlawka330_advB2Span2Cap64p36_0_2,cap_Hlawka330_advB2Span2Cap64p36_0_4,cap_Hlawka330_advB2Span2Cap64p36_0_6,cap_Hlawka330_advB2Span2Cap64p36_0_7,cap_Hlawka330_advB2Span2Cap64p36_0_8]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p36_3_0 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 3419842587386185437933483430527219245955302124965458719336413392449329671451897409817173375025310375800044829217347290427591557907068566776149986783999400718741282966066091691316148866210314776662579584017542918412904524934754629386973700710932610 (-2206942377194999109489/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_3_1 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 3664550277867109240961098840737121707643132856449291047291955077119750404667197890024603173439002462768701965094994000614930127251556123538692037630362625087300343545999889392576323577488333839988847861772797594595021813091991645222847379914838146 (-10551771801950727/2500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_3_2 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 2988220241954538671410845325894604485862559546461828315645872745450874243936566696438314019922990461842032787892697613406985785118989501914437322654950853788751633394013155047017562684857685102383958362993586736010076046891687592317149318136598658 (-1042222058241758395173/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_3_3 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 3831274341396659882723122532683598746419217842131184872215726468210713300554160880013177061839241152666224298421625291226374640553328833154779454627119604252347109216171713080226716294718009226991246642760942512459894986606436878761895452736458882 (-2206368010070435749143/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p36_3 : ChartTree 21 6 :=
  .split 1 false
    (.split 0 true
      (.split 1 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p36_3_0)
        (.leaf leaf_Hlawka330_advB2Span2Cap64p36_3_1))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p36_3_2))
    (.leaf leaf_Hlawka330_advB2Span2Cap64p36_3_3)

private theorem support_Hlawka330_advB2Span2Cap64p36_3 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p36_3.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p36_3_0_valid : leaf_Hlawka330_advB2Span2Cap64p36_3_0.Valid model_Hlawka330_advB2Span2Cap64p36_3 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p36_3_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_3_1_valid : leaf_Hlawka330_advB2Span2Cap64p36_3_1.Valid model_Hlawka330_advB2Span2Cap64p36_3 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p36_3_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_3_2_valid : leaf_Hlawka330_advB2Span2Cap64p36_3_2.Valid model_Hlawka330_advB2Span2Cap64p36_3 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_3) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p36_3_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_3_3_valid : leaf_Hlawka330_advB2Span2Cap64p36_3_3.Valid model_Hlawka330_advB2Span2Cap64p36_3 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_3) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p36_3_3 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p36_3 : tree_Hlawka330_advB2Span2Cap64p36_3.Valid model_Hlawka330_advB2Span2Cap64p36_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p36_3_0_valid,leaf_Hlawka330_advB2Span2Cap64p36_3_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p36_3_2_valid⟩,leaf_Hlawka330_advB2Span2Cap64p36_3_3_valid⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p36_3 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p36_3.orders model_Hlawka330_advB2Span2Cap64p36_3.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p36_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p36_3.orders model_Hlawka330_advB2Span2Cap64p36_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p36_3.orders model_Hlawka330_advB2Span2Cap64p36_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p36_3.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_7_valid
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_8_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p36_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p36_3.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p36_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p36_3.signs i (model_Hlawka330_advB2Span2Cap64p36_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p36_3 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p36_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p36_3 valid_Hlawka330_advB2Span2Cap64p36_3
private def model_Hlawka330_advB2Span2Cap64p36_4 : ChartReplay 128 29 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 1487052350372388762012664842493159705533469694831740774352083149567619950454696879522524199932548712542203511766570822481251298914426137736196057869081600300106256301589411552944476218947963894807385678681275221069769530769556474862209981052747925549164491537883486892875600075148110584009449965652997916722805891395147754233734023589066038998947022721381779228961842375681686815799467178251571492238719112613171038368872270298512750739716166056903147540510923950272351676861862200013068661887354523150425108973416050907547631465642099976271646840936804093397664728540021534717698441243239666783704155588419849566396031568528003151456561707947732792622462151216179971821169740774304844478583054315405977346509480555780559653610886971175085122949914146 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p36_0_0,cap_Hlawka330_advB2Span2Cap64p36_0_1,cap_Hlawka330_advB2Span2Cap64p36_0_5,cap_Hlawka330_advB2Span2Cap64p36_0_2,cap_Hlawka330_advB2Span2Cap64p36_0_4,cap_Hlawka330_advB2Span2Cap64p36_0_6,cap_Hlawka330_advB2Span2Cap64p36_0_7,cap_Hlawka330_advB2Span2Cap64p36_0_3]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p36_4_0 : ReplayLeaf 29 8 := (decodeReplayLeaf 16 403937844196027443032267741882797959818724763611340246730864731377404815278847250993569352347324822437435705401840979956605621942070209948746034214361320763100601578890504889495898818241065460837085433061320184715844800073579679010459225827291392 (-2149033742202881425563/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_4_1 : ReplayLeaf 29 8 := (decodeReplayLeaf 16 2208531163650024619973882675455673357702930594533353458557995409698249085454488346613907060027660835873620056952585564321862744318527843634286327752011596118345394107983513344357640015845702584060613787619923064288391862161773381275306918811496578 (-425107952953069072779/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_4_2 : ReplayLeaf 29 8 := (decodeReplayLeaf 16 1891089969894090589238389301554113550218141841682829392813274974184890537443583087793314072866531556857150468127411496787248942307882368352566712818694445311370239846198294948539278757228532183678332174884608712046517315364525467770520562264027266 (-268297355122980494937/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_4_3 : ReplayLeaf 29 8 := (decodeReplayLeaf 16 2663588089524439449452616142728459263549498771776987407284845180616047399661384372399596387641677989302422891190377381565173858453185940628489062233899442968714735894166628745841610398735715185848648353523229958687156183518692619962318826262429956 (-10629043189915420263/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_4_4 : ReplayLeaf 29 8 := (decodeReplayLeaf 16 2271964948686471700555074393638859633001649281324183932608004693855146142794864553924823224080374503421532764876171911584180358087607830996230130914827751058988171420124389833159049541454726126186187783555704322963040882630300475040805962143977602 (-53820462629135191527/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_4_5 : ReplayLeaf 29 8 := (decodeReplayLeaf 16 2610051148628406048616991978296089317974054053777550341288164456609704627364571694949049960295202869863544232660860719946700454952013783909384468617382835061626052348934456707720693810750278220809034261353202138755646539916096433009620966709334146 (-275511217612962512097/62500000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p36_4 : ChartTree 29 8 :=
  .split 1 false
    (.split 0 true
      (.split 1 true
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p36_4_0)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p36_4_1))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p36_4_2))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p36_4_3))
    (.split 1 true
      (.leaf leaf_Hlawka330_advB2Span2Cap64p36_4_4)
      (.leaf leaf_Hlawka330_advB2Span2Cap64p36_4_5))

private theorem support_Hlawka330_advB2Span2Cap64p36_4 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p36_4.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p36_4_0_valid : leaf_Hlawka330_advB2Span2Cap64p36_4_0.Valid model_Hlawka330_advB2Span2Cap64p36_4 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p36_4_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_4_1_valid : leaf_Hlawka330_advB2Span2Cap64p36_4_1.Valid model_Hlawka330_advB2Span2Cap64p36_4 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p36_4_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_4_2_valid : leaf_Hlawka330_advB2Span2Cap64p36_4_2.Valid model_Hlawka330_advB2Span2Cap64p36_4 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p36_4_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_4_3_valid : leaf_Hlawka330_advB2Span2Cap64p36_4_3.Valid model_Hlawka330_advB2Span2Cap64p36_4 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_4) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p36_4_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_4_4_valid : leaf_Hlawka330_advB2Span2Cap64p36_4_4.Valid model_Hlawka330_advB2Span2Cap64p36_4 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_4) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p36_4_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_4_5_valid : leaf_Hlawka330_advB2Span2Cap64p36_4_5.Valid model_Hlawka330_advB2Span2Cap64p36_4 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_4) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p36_4_5 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p36_4 : tree_Hlawka330_advB2Span2Cap64p36_4.Valid model_Hlawka330_advB2Span2Cap64p36_4 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p36_4_0_valid,leaf_Hlawka330_advB2Span2Cap64p36_4_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p36_4_2_valid⟩,leaf_Hlawka330_advB2Span2Cap64p36_4_3_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p36_4_4_valid,leaf_Hlawka330_advB2Span2Cap64p36_4_5_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p36_4 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p36_4.orders model_Hlawka330_advB2Span2Cap64p36_4.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p36_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p36_4.orders model_Hlawka330_advB2Span2Cap64p36_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p36_4.orders model_Hlawka330_advB2Span2Cap64p36_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p36_4.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_7_valid
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_3_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p36_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p36_4.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p36_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p36_4.signs i (model_Hlawka330_advB2Span2Cap64p36_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p36_4 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p36_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p36_4 valid_Hlawka330_advB2Span2Cap64p36_4
private def model_Hlawka330_advB2Span2Cap64p36_5 : ChartReplay 128 10 4 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 4429700100093770412916604877890476718622603279253206431405057137676834908975719198395241578639772643597211614410353217593263534800803370113365659916978353159359495703704985117812724757636676898416383575510718049116161388284525418233040317234212772465537119917 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p36_0_0,cap_Hlawka330_advB2Span2Cap64p36_0_7,cap_Hlawka330_advB2Span2Cap64p36_0_2,cap_Hlawka330_advB2Span2Cap64p36_0_8]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p36_5_0 : ReplayLeaf 10 4 := (decodeReplayLeaf 16 2322018138557570679630913016317589287974806908171456335486439163738035030425215540121067743808735671501521153382435849625581758677194808955724579577432568093070512263042697465952211293133650086077264982030757275828199430006765750870810357419139204 (-54833899177228018713/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_5_1 : ReplayLeaf 10 4 := (decodeReplayLeaf 16 3567805306713161681480528256260138503290993866479932304205680697563366844314086991395082290522087419567675377810362705474649991138950241136510472772924277900462044921581072881675389100144531759903446588723506362624592026207351292119687119340732546 (-1295632913336058519/312500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_5_2 : ReplayLeaf 10 4 := (decodeReplayLeaf 16 3779895128296016305260811193992818427307066872583995500409460249326574142461397076765317722140260045307630498766314759170979784738401587230444588882466885784256106510755697157836369899908610874862226909507122899777235276974413813926417696677060738 (-544194899584351318323/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p36_5 : ChartTree 10 4 :=
  .split 1 false
    (.split 1 true
      (.leaf leaf_Hlawka330_advB2Span2Cap64p36_5_0)
      (.leaf leaf_Hlawka330_advB2Span2Cap64p36_5_1))
    (.leaf leaf_Hlawka330_advB2Span2Cap64p36_5_2)

private theorem support_Hlawka330_advB2Span2Cap64p36_5 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p36_5.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p36_5_0_valid : leaf_Hlawka330_advB2Span2Cap64p36_5_0.Valid model_Hlawka330_advB2Span2Cap64p36_5 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_5) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p36_5_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_5_1_valid : leaf_Hlawka330_advB2Span2Cap64p36_5_1.Valid model_Hlawka330_advB2Span2Cap64p36_5 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_5) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p36_5_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_5_2_valid : leaf_Hlawka330_advB2Span2Cap64p36_5_2.Valid model_Hlawka330_advB2Span2Cap64p36_5 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_5) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p36_5_2 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p36_5 : tree_Hlawka330_advB2Span2Cap64p36_5.Valid model_Hlawka330_advB2Span2Cap64p36_5 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_Hlawka330_advB2Span2Cap64p36_5_0_valid,leaf_Hlawka330_advB2Span2Cap64p36_5_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p36_5_2_valid⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p36_5 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p36_5.orders model_Hlawka330_advB2Span2Cap64p36_5.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p36_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p36_5.orders model_Hlawka330_advB2Span2Cap64p36_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p36_5.orders model_Hlawka330_advB2Span2Cap64p36_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p36_5.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_7_valid
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_8_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p36_5.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p36_5.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p36_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p36_5.signs i (model_Hlawka330_advB2Span2Cap64p36_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p36_5 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p36_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p36_5 valid_Hlawka330_advB2Span2Cap64p36_5
private def model_Hlawka330_advB2Span2Cap64p36_6 : ChartReplay 128 41 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 116668909979403679465199894008698845809079959720370612469380444956989847078971311279257464424788283045746026712463371011927576368107508681743050226009841951318909642957340198844977346390515658336603171591949145075864862992316213418675918142546936716246012534530533286580996383383036701350717738600884067833519327751942367744790316123809617877416137546816517037512865420209739422867354652353178129850634446509431530126570118168835060983466817508423698323903235590716645127164315703148515698388760576988113901941996383038681503788170678992000331554093667989228275337878698433699137684238785714482802089167770084955058946012528855269624071814857280064829322524423755864891494057706624223089822439681612271447976106711921684377529170556665575759467488503278690717340254773641546734330204786512886975266141446518727422157154738656028266133739925220577118745659102388095132791799070244592093361181633029914966936213532398320634304362258239825891450480983274960587292598392921337844695193546713814889822543297507841257800196151648983767870158771387023801020376901900404 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p36_0_0,cap_Hlawka330_advB2Span2Cap64p36_0_1,cap_Hlawka330_advB2Span2Cap64p36_0_2,cap_Hlawka330_advB2Span2Cap64p36_0_8,cap_Hlawka330_advB2Span2Cap64p36_0_6,cap_Hlawka330_advB2Span2Cap64p36_0_7,cap_Hlawka330_advB2Span2Cap64p36_0_3]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p36_6_0 : ReplayLeaf 41 7 := (decodeReplayLeaf 16 366607512379108790074362960011569914325057999246535222448745638415152142597274845011572791644985096721930070919373657102412108234835773699688754366050840398644111686226524158530805078776636348316537556397216299495330694116618102461799748884648192 (-2160387277972800183957/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_6_1 : ReplayLeaf 41 7 := (decodeReplayLeaf 16 923648463137998343018484809317964700472826001109655096928427133808485966769191647729505623575930644267050632602409287136529500826165298020636542159259936830424688590953352244398389269342495970235596208078997857556635030221159382889407466473718017 (-2194935538747911109833/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_6_2 : ReplayLeaf 41 7 := (decodeReplayLeaf 16 3634259546006114578362499752176744423193754744965246382051546175277215747414208083883356441421012687434972610277423466792576728526856699834030304234818719238071100567912605510870413739493324056996923244192282311860645985790364889993425285604728962 (-104645522338552563/25000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_6_3 : ReplayLeaf 41 7 := (decodeReplayLeaf 16 3662004138231004262392943044016090385471960927084923362691329568233109990797964006302958620644526629459859959255229870895055838681801218512779988958518263013612273091256553922156161353516307231084689396560759650351402598342787772726344717176934530 (-5463672532014476553/1250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_6_4 : ReplayLeaf 41 7 := (decodeReplayLeaf 16 2364586534321624695176198472818359990098827526251929415462403760172671269492109297791392412958586498555232018725566077226885288956748297370830914836270512082798759318811924338954546948467153027528830906800678515357718409701478941035428618479718530 (-2125543371767708456601/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_6_5 : ReplayLeaf 41 7 := (decodeReplayLeaf 16 2460184007913695116313191417459471223591110712934636832857810585102884671815160876449146727919323269461929689370422738163151150916115881490790985312854879855520392443921752854689891972408972742588851706388393500058032405859586087677507125752074370 (-437574092401238431647/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_6_6 : ReplayLeaf 41 7 := (decodeReplayLeaf 16 1991447520195570349149831800217560135640336087992410195170171825725273384870826209444315487635509021782070850398683488781343621104428560004661868723086176586307751549553922782894472379319376914384015540728622850924226472444170503012934847711232129 (-107376028440192938943/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_6_7 : ReplayLeaf 41 7 := (decodeReplayLeaf 16 1598616739431173371728471121011484144429710539806334493250330004335637578179394915314342531878896180523952973305547797821295648572036644316763462882769155211079589554487500359348121055844354331806911708956290305004448962187892714206081813632958726 (-2203089573377458273623/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p36_6 : ChartTree 41 7 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p36_6_0)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p36_6_1))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p36_6_2))
      (.split 2 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p36_6_3)
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p36_6_4)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p36_6_5))))
    (.split 0 false
      (.leaf leaf_Hlawka330_advB2Span2Cap64p36_6_6)
      (.leaf leaf_Hlawka330_advB2Span2Cap64p36_6_7))

private theorem support_Hlawka330_advB2Span2Cap64p36_6 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p36_6.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p36_6_0_valid : leaf_Hlawka330_advB2Span2Cap64p36_6_0.Valid model_Hlawka330_advB2Span2Cap64p36_6 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p36_6_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_6_1_valid : leaf_Hlawka330_advB2Span2Cap64p36_6_1.Valid model_Hlawka330_advB2Span2Cap64p36_6 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p36_6_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_6_2_valid : leaf_Hlawka330_advB2Span2Cap64p36_6_2.Valid model_Hlawka330_advB2Span2Cap64p36_6 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_6) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p36_6_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_6_3_valid : leaf_Hlawka330_advB2Span2Cap64p36_6_3.Valid model_Hlawka330_advB2Span2Cap64p36_6 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_6) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p36_6_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_6_4_valid : leaf_Hlawka330_advB2Span2Cap64p36_6_4.Valid model_Hlawka330_advB2Span2Cap64p36_6 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p36_6_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_6_5_valid : leaf_Hlawka330_advB2Span2Cap64p36_6_5.Valid model_Hlawka330_advB2Span2Cap64p36_6 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p36_6_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_6_6_valid : leaf_Hlawka330_advB2Span2Cap64p36_6_6.Valid model_Hlawka330_advB2Span2Cap64p36_6 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_6) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p36_6_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_6_7_valid : leaf_Hlawka330_advB2Span2Cap64p36_6_7.Valid model_Hlawka330_advB2Span2Cap64p36_6 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_6) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p36_6_7 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p36_6 : tree_Hlawka330_advB2Span2Cap64p36_6.Valid model_Hlawka330_advB2Span2Cap64p36_6 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p36_6_0_valid,leaf_Hlawka330_advB2Span2Cap64p36_6_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p36_6_2_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p36_6_3_valid,⟨leaf_Hlawka330_advB2Span2Cap64p36_6_4_valid,leaf_Hlawka330_advB2Span2Cap64p36_6_5_valid⟩⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p36_6_6_valid,leaf_Hlawka330_advB2Span2Cap64p36_6_7_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p36_6 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p36_6.orders model_Hlawka330_advB2Span2Cap64p36_6.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p36_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p36_6.orders model_Hlawka330_advB2Span2Cap64p36_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p36_6.orders model_Hlawka330_advB2Span2Cap64p36_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p36_6.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_8_valid
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_7_valid
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_3_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p36_6.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p36_6.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p36_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p36_6.signs i (model_Hlawka330_advB2Span2Cap64p36_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p36_6 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p36_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p36_6 valid_Hlawka330_advB2Span2Cap64p36_6
private def model_Hlawka330_advB2Span2Cap64p36_7 : ChartReplay 128 14 5 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 102599228543835825809287373787534702245984933866149237487677841994024441321727646786054504543882371341671347813127427133203034417538449619998668752315102786391291624261107045555394768211017907663285789505627235085261619371826977954031033302072206043472773174267566127043448423050303744341912476006776836701692193818938851048785302395703993538290590895096984994716 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p36_0_0,cap_Hlawka330_advB2Span2Cap64p36_0_7,cap_Hlawka330_advB2Span2Cap64p36_0_1,cap_Hlawka330_advB2Span2Cap64p36_0_5,cap_Hlawka330_advB2Span2Cap64p36_0_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p36_7_0 : ReplayLeaf 14 5 := (decodeReplayLeaf 16 587947198373867767098821425097781924291555380525002401694236208791190681470006528820736015248450760325390640643862857187177368187523465202784673368106921581515403661174531806289786292216876585345314448031399624544433457040123354193066701442650368 (-2139995829544939808067/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_7_1 : ReplayLeaf 14 5 := (decodeReplayLeaf 16 948571469427455619704787932064757283452523203538714049433782497878967148818463537930894731399657495368823228818496356310062176516776471722419523149557296447031468229098373576276407259613237521838267997513431447506382032596477461784396219805556866 (-10597771281426436659/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_7_2 : ReplayLeaf 14 5 := (decodeReplayLeaf 16 2551623687990619927158219641819137718252349665604270079587995196893451867595379672417224205826349981930981669655267293048478641042453989175776503329251823776880807323656677697321780299723838573416190945048174265598502992840436952091270533721129090 (-674730842659727157/156250000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_7_3 : ReplayLeaf 14 5 := (decodeReplayLeaf 16 3003704074734832450120109604188427711922213971312053521756315421336902464018400866993771523893629175024150450080159767557605240117742007519751067215854037393573912932842033657554675132875814190270899549004448760850142912143169275683189284355817601 (-1075500159068578150263/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p36_7_4 : ReplayLeaf 14 5 := (decodeReplayLeaf 16 2262341701513257041567281887596338966844106412322377111163506605672064369080732123923939369230365735734736621450047507705892156892748312735950602872619859884950340407220742241677003172261378847813597568502642224728953833581364863712942556543291652 (-337663976451243/78125000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p36_7 : ChartTree 14 5 :=
  .split 0 true
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p36_7_0)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p36_7_1))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p36_7_2))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p36_7_3))
    (.leaf leaf_Hlawka330_advB2Span2Cap64p36_7_4)

private theorem support_Hlawka330_advB2Span2Cap64p36_7 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p36_7.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p36_7_0_valid : leaf_Hlawka330_advB2Span2Cap64p36_7_0.Valid model_Hlawka330_advB2Span2Cap64p36_7 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p36_7_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_7_1_valid : leaf_Hlawka330_advB2Span2Cap64p36_7_1.Valid model_Hlawka330_advB2Span2Cap64p36_7 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p36_7_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_7_2_valid : leaf_Hlawka330_advB2Span2Cap64p36_7_2.Valid model_Hlawka330_advB2Span2Cap64p36_7 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_7) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p36_7_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_7_3_valid : leaf_Hlawka330_advB2Span2Cap64p36_7_3.Valid model_Hlawka330_advB2Span2Cap64p36_7 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_7) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p36_7_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p36_7_4_valid : leaf_Hlawka330_advB2Span2Cap64p36_7_4.Valid model_Hlawka330_advB2Span2Cap64p36_7 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p36_7) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p36_7_4 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p36_7 : tree_Hlawka330_advB2Span2Cap64p36_7.Valid model_Hlawka330_advB2Span2Cap64p36_7 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p36_7_0_valid,leaf_Hlawka330_advB2Span2Cap64p36_7_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p36_7_2_valid⟩,leaf_Hlawka330_advB2Span2Cap64p36_7_3_valid⟩,leaf_Hlawka330_advB2Span2Cap64p36_7_4_valid⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p36_7 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p36_7.orders model_Hlawka330_advB2Span2Cap64p36_7.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p36_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p36_7.orders model_Hlawka330_advB2Span2Cap64p36_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p36_7.orders model_Hlawka330_advB2Span2Cap64p36_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p36_7.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_7_valid
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p36_0_4_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p36_7.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p36_7.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p36_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p36_7.signs i (model_Hlawka330_advB2Span2Cap64p36_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p36_7 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p36_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p36_7 valid_Hlawka330_advB2Span2Cap64p36_7
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (17/5 : ℝ)≤p) (hb : p≤(69/20 : ℝ))
    (i : Fin 8) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 8 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]]]
    let S : Fin 8 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,true,true]],![![true,true,true],![true,true,false],![false,true,true]],![![true,true,true],![true,true,false],![true,true,false]],![![true,true,true],![true,true,false],![false,true,false]],![![true,true,true],![true,true,false],![true,false,true]],![![true,true,true],![true,true,false],![false,false,true]],![![true,true,true],![true,true,false],![true,false,false]],![![true,true,true],![true,true,false],![false,false,false]]]
    OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p36_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p36_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p36_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p36_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p36_4 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p36_5 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p36_6 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p36_7 p ha hb X h

#print axioms solution
