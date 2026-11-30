-- Prove2me | solution 1 for Hlawka330.advB2Span2Cap64p2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:25:06.795848+00:00
-- url     : https://prove2.me/submissions/f68d02c1-5e1b-42c0-85a1-a9868fc6e6f0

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
private def cap_Hlawka330_advB2Span2Cap64p2_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5395607/100000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p2_0_0_valid : cap_Hlawka330_advB2Span2Cap64p2_0_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p2_0_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p2_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p2_0_1_valid : cap_Hlawka330_advB2Span2Cap64p2_0_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p2_0_1) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p2_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(1268841/25000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p2_0_2_valid : cap_Hlawka330_advB2Span2Cap64p2_0_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p2_0_2) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p2_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(19915681/50000000:ℚ),(1268841/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p2_0_3_valid : cap_Hlawka330_advB2Span2Cap64p2_0_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p2_0_3) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p2_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3355939925491/5000000000000:ℚ),(38116687/100000000:ℚ),(38116687/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p2_0_4_valid : cap_Hlawka330_advB2Span2Cap64p2_0_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p2_0_4) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p2_0 : ChartReplay 128 86 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 1271243476322165919998106239187957526911635894371295181604757286339002307656854714614631680442284784031254192937946730678849161410867037803509044832204005750022740950225988902179207935273701688326722710225549701350595509267021980087206791579109126953828550772713574536577265441272557356587927928232688634461361195449643696475706516370538050799912008748904089886584818713183840898115510822591835506316196484331207325857502516431942026828050315188679241923721281500930479886167796237482704917908999636623362881954327413887030022245713052148858783573764612835878790449845646415652394212497323894334185530531092955950678668678408796267736903247819114800838257502364693622744867582601306594731523603408863539567078942528059323223963921028584102470680363174818513344056116309383710609608872674376657802439835597346517130214155281535555821570520041298901772199257520929499127060876809888253263256634177311640307030122626424221727756768837652541069237381186608607319776015002038259534796437731741173536753886423329434544385083822395845722473853989783524124247759787848104393831611706196927781955336503931587227096281073614385087668801773427868047260268005326108588437133726189660267640757083932910540151922114391039704298808178696250312992239144481198881075268928124733395285663828009222850777873643443836901777293637820368505417927699183091014577068778667554739916097609740650249125172330530200653039075389010727892098195348865207413846336717736520575462834177459921445217612499083800390057980659670253488422638903216267793240536201248055849924345047076157093201779237734360859810499699009804964148598605941839302444321356560417107796898265896453580714513502803133822617520385862351198134400852972276177040135610110628314085552989788062687747500927824948379463940513737910002657557401810297181831598475387523818031543373399823178565302826917066181373178874983696784308389475413548609924207874813450420660316598438575279156476792500280023281613079675177182753966233088268480822051574577022703926690588330171873582391938009763685506600150900012396441116219067198955276207737240570176320960556678058751001111805069485675970902020181427083136017339134514929222899386004324236552529119881474531682385407658833834443668391738225818302307042 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p2_0_0,cap_Hlawka330_advB2Span2Cap64p2_0_1,cap_Hlawka330_advB2Span2Cap64p2_0_2,cap_Hlawka330_advB2Span2Cap64p2_0_3,cap_Hlawka330_advB2Span2Cap64p2_0_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p2_0_0 : ReplayLeaf 86 5 := (decodeReplayLeaf 12 8196303860346812316902665051660188006345618302561419540276651498248348267560150606535152940283893898413079971778175168791073298526583601319082070413859497685019466798018796713269461248 (-5381267310600801693/1250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_0_1 : ReplayLeaf 86 5 := (decodeReplayLeaf 16 505964846517277494793744139680642392986568885094865506629218010896143853185716373859506543494908779901207415688879398269615403933355626869757129722535005708474874660814299394990122882013519095233161619501302669009215035120156912240332630008463616 (-2668641161315833143/625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_0_2 : ReplayLeaf 86 5 := (decodeReplayLeaf 16 801130808746097631064702463747386532582646137879049488556172482565776955145609453447930696410950353467466273465405346709232352825575850057520340292501728308533963547140643293099630348015712597824753833754706471910723383744162775314860597288206595 (-2195874424660050486537/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_0_3 : ReplayLeaf 86 5 := (decodeReplayLeaf 16 425778873377062546577148149028042133009994536511114695105307745806040325015601402577183033404073194726023704823500336293256216966138548657884568890423217181011950188387857180585459296582746812826657033119739251713587777257391356569202689333199107 (-1064258937794634492441/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_0_4 : ReplayLeaf 86 5 := (decodeReplayLeaf 16 766639305933183162959531414709211098166690428276547769197861861969844868310108307803300635627333782356801570425543742863394105828188721697194034933543263762919480366640936790564428675323408607248475250428192533583949337678692052991308703826911488 (-1098860496968781839007/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_0_5 : ReplayLeaf 86 5 := (decodeReplayLeaf 11 1421573982621228139733072676505741150459050675742905116666008746877743368889534052176494776448718629099826097014029784213396603802005915686256262542353085180189880025347 (-2147642781268844391009/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_0_6 : ReplayLeaf 86 5 := (decodeReplayLeaf 16 2107404577699596377708831713049343307253949676547929426529120977000781099209159070232973654317317022056718590693271047192884801475556444438851411398468258079263029991891253902016558845917879358155028311356605724671649149036560897542335638858105088 (-2202093335827653793713/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_0_7 : ReplayLeaf 86 5 := (decodeReplayLeaf 16 2696945899649107794280255506052554832883834417256208244120383564218605697031309969767562053061039317224941512358231886397607937878264052136378717342112610937310485830195597226928796004406660147736263470536277888294846943656531407357847528104370432 (-1093494213932012380449/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_0_8 : ReplayLeaf 86 5 := (decodeReplayLeaf 16 2378778830009519038656687589798470692467627036038160108455217254479592132149832652304431817921522901687677025530553281180525451360416076271124805534914448862817662004056154970677414904087883391014403562455110435156718049344211751659269389369979136 (-2193330425479247343627/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_0_9 : ReplayLeaf 86 5 := (decodeReplayLeaf 16 1324319943279796028521220653341121723260535007688148146734831609814610756046847192792055331434191047469526642010997746399242238275409202012524077568967407783307854434772659402879067005804905052501352773931341443940745686983980110819463176136864000 (-13770692631971015493/3125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_0_10 : ReplayLeaf 86 5 := (decodeReplayLeaf 16 1205014344371620782144838456088112560263035303420637908158257854326768384346490629315333303305981900770257885809059280159275623605242027436377496177851901173416382368039970435662513552364687101309101617287296118921678842329325175581288683205722371 (-2149885170316965003/488281250000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_0_11 : ReplayLeaf 86 5 := (decodeReplayLeaf 16 473675507564683711774738918318082810591549192897502987648319027473267171633029764591892083129567581488158260177383496425702351396546786880202361569210320643847018604506370096605359603483388281986116571739770129982580870995864728076569615266238593 (-2138445339852169789587/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_0_12 : ReplayLeaf 86 5 := (decodeReplayLeaf 16 775715333125067677326029886694992934781753258369501463430218038844008581643824925708349083416358926474499809179196701288007067510188040583827428575840793088015422473515053270076173292525377455050033081524859119953027435576424837150405358036443266 (-10665258678922295331/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_0_13 : ReplayLeaf 86 5 := (decodeReplayLeaf 16 2640626365073915536512486266003668154700104355551361041956380780926630344801731227253165083960194032531768546190435655847203620948679629914845610147317328945289202171709291687374202440983982411325420160261003955386049644798893166987501835640045828 (-68820376284416425917/15625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_0_14 : ReplayLeaf 86 5 := (decodeReplayLeaf 16 2657712969729650957473004627429227700595505268826938830458260295982694495267044758036442540801048685126728840851581273456335558949878530015583892110120013578357238742809531123978219007885296101747809701109229375870941447234879105843487898360811780 (-1093134142233928198767/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_0_15 : ReplayLeaf 86 5 := (decodeReplayLeaf 16 2038799070250235425628843625275062296725139853347271099942190113175401854077162516523506254491989602907418194456078228741270966060581566237273467837955079877094822335999906972451824949599905780866876580069371050321249399125664699083187632296997124 (-1096093196670028660749/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_0_16 : ReplayLeaf 86 5 := (decodeReplayLeaf 16 1370458383552441287840161956955414646086297054581098274091396953439396991684526374481386003419939167533043667469371607826312225532402237444804882524793419912635470618815328770804625588359378626691526383254347476709573686779767338907659693648814340 (-1101747044693850534981/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_0_17 : ReplayLeaf 86 5 := (decodeReplayLeaf 16 1437342006509167702205276871553599170052659234821629700037318165559015812000034545262796308460714684917579816351985406102863106175654014918561000185644167592765475026170826982708218039297838864743110355970512096489518444622834179222667712363073796 (-88031173438041339537/20000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_0_18 : ReplayLeaf 86 5 := (decodeReplayLeaf 13 18154693546225366785788050569216318434717186523595435022739929632108744435066027468476291058576163010052826117453727673813079170144880515557683330573202051245115786713598468393390452476828049560113281 (-2070342237557614026249/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_0_19 : ReplayLeaf 86 5 := (decodeReplayLeaf 16 158986510718989400597858648893842988509981344453662516596187431652097951987580713333406869781667224057807662301736542657796691420617438523712305290218991362023143957111881013142099298363441643601955037171891635779425599746552662987859109034070276 (-1086412870757661912801/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_0_20 : ReplayLeaf 86 5 := (decodeReplayLeaf 16 119327765565358243813177485744380669682720217536731973553948628320042681924215973851154148495201433648688289923914630417806834761280752692051393238821441523755139204908171149858030353682436125527231598916028033997313935089979783886100161828970626 (-13581524838565674663/3125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_0_21 : ReplayLeaf 86 5 := (decodeReplayLeaf 12 9048164723127979198285461351941863709422488389419908750329047696983447211082620490555745734585032529562798910487179071529774269068105000245672925793470138897260075989702142615241556228 (-437405088161647925811/100000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p2_0 : ChartTree 86 5 :=
  .split 0 true
    (.split 1 false
      (.split 0 false
        (.split 1 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p2_0_0)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p2_0_1))
        (.split 1 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p2_0_2)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p2_0_3)))
      (.split 1 true
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p2_0_4)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p2_0_5))
        (.split 0 false
          (.split 2 false
            (.split 2 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p2_0_6)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p2_0_7))
            (.split 2 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p2_0_8)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p2_0_9)))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p2_0_10))))
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p2_0_11)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p2_0_12))
        (.split 1 false
          (.split 2 false
            (.split 2 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p2_0_13)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p2_0_14))
            (.split 2 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p2_0_15)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p2_0_16)))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p2_0_17)))
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p2_0_18)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p2_0_19))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p2_0_20)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p2_0_21))))

private theorem support_Hlawka330_advB2Span2Cap64p2_0 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p2_0.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p2_0_0_valid : leaf_Hlawka330_advB2Span2Cap64p2_0_0.Valid model_Hlawka330_advB2Span2Cap64p2_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p2_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_0_1_valid : leaf_Hlawka330_advB2Span2Cap64p2_0_1.Valid model_Hlawka330_advB2Span2Cap64p2_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p2_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_0_2_valid : leaf_Hlawka330_advB2Span2Cap64p2_0_2.Valid model_Hlawka330_advB2Span2Cap64p2_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p2_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_0_3_valid : leaf_Hlawka330_advB2Span2Cap64p2_0_3.Valid model_Hlawka330_advB2Span2Cap64p2_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p2_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_0_4_valid : leaf_Hlawka330_advB2Span2Cap64p2_0_4.Valid model_Hlawka330_advB2Span2Cap64p2_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p2_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_0_5_valid : leaf_Hlawka330_advB2Span2Cap64p2_0_5.Valid model_Hlawka330_advB2Span2Cap64p2_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p2_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_0_6_valid : leaf_Hlawka330_advB2Span2Cap64p2_0_6.Valid model_Hlawka330_advB2Span2Cap64p2_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false false).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p2_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_0_7_valid : leaf_Hlawka330_advB2Span2Cap64p2_0_7.Valid model_Hlawka330_advB2Span2Cap64p2_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p2_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_0_8_valid : leaf_Hlawka330_advB2Span2Cap64p2_0_8.Valid model_Hlawka330_advB2Span2Cap64p2_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p2_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_0_9_valid : leaf_Hlawka330_advB2Span2Cap64p2_0_9.Valid model_Hlawka330_advB2Span2Cap64p2_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p2_0_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_0_10_valid : leaf_Hlawka330_advB2Span2Cap64p2_0_10.Valid model_Hlawka330_advB2Span2Cap64p2_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p2_0_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_0_11_valid : leaf_Hlawka330_advB2Span2Cap64p2_0_11.Valid model_Hlawka330_advB2Span2Cap64p2_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p2_0_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_0_12_valid : leaf_Hlawka330_advB2Span2Cap64p2_0_12.Valid model_Hlawka330_advB2Span2Cap64p2_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p2_0_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_0_13_valid : leaf_Hlawka330_advB2Span2Cap64p2_0_13.Valid model_Hlawka330_advB2Span2Cap64p2_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p2_0_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_0_14_valid : leaf_Hlawka330_advB2Span2Cap64p2_0_14.Valid model_Hlawka330_advB2Span2Cap64p2_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p2_0_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_0_15_valid : leaf_Hlawka330_advB2Span2Cap64p2_0_15.Valid model_Hlawka330_advB2Span2Cap64p2_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p2_0_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_0_16_valid : leaf_Hlawka330_advB2Span2Cap64p2_0_16.Valid model_Hlawka330_advB2Span2Cap64p2_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p2_0_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_0_17_valid : leaf_Hlawka330_advB2Span2Cap64p2_0_17.Valid model_Hlawka330_advB2Span2Cap64p2_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p2_0_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_0_18_valid : leaf_Hlawka330_advB2Span2Cap64p2_0_18.Valid model_Hlawka330_advB2Span2Cap64p2_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p2_0_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_0_19_valid : leaf_Hlawka330_advB2Span2Cap64p2_0_19.Valid model_Hlawka330_advB2Span2Cap64p2_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p2_0_19 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_0_20_valid : leaf_Hlawka330_advB2Span2Cap64p2_0_20.Valid model_Hlawka330_advB2Span2Cap64p2_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p2_0_20 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_0_21_valid : leaf_Hlawka330_advB2Span2Cap64p2_0_21.Valid model_Hlawka330_advB2Span2Cap64p2_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p2_0_21 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p2_0 : tree_Hlawka330_advB2Span2Cap64p2_0.Valid model_Hlawka330_advB2Span2Cap64p2_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p2_0_0_valid,leaf_Hlawka330_advB2Span2Cap64p2_0_1_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p2_0_2_valid,leaf_Hlawka330_advB2Span2Cap64p2_0_3_valid⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p2_0_4_valid,leaf_Hlawka330_advB2Span2Cap64p2_0_5_valid⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p2_0_6_valid,leaf_Hlawka330_advB2Span2Cap64p2_0_7_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p2_0_8_valid,leaf_Hlawka330_advB2Span2Cap64p2_0_9_valid⟩⟩,leaf_Hlawka330_advB2Span2Cap64p2_0_10_valid⟩⟩⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p2_0_11_valid,leaf_Hlawka330_advB2Span2Cap64p2_0_12_valid⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p2_0_13_valid,leaf_Hlawka330_advB2Span2Cap64p2_0_14_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p2_0_15_valid,leaf_Hlawka330_advB2Span2Cap64p2_0_16_valid⟩⟩,leaf_Hlawka330_advB2Span2Cap64p2_0_17_valid⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p2_0_18_valid,leaf_Hlawka330_advB2Span2Cap64p2_0_19_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p2_0_20_valid,leaf_Hlawka330_advB2Span2Cap64p2_0_21_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p2_0 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p2_0.orders model_Hlawka330_advB2Span2Cap64p2_0.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p2_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p2_0.orders model_Hlawka330_advB2Span2Cap64p2_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p2_0.orders model_Hlawka330_advB2Span2Cap64p2_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p2_0.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p2_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p2_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p2_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p2_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p2_0_4_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p2_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p2_0.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p2_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p2_0.signs i (model_Hlawka330_advB2Span2Cap64p2_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p2_0 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p2_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p2_0 valid_Hlawka330_advB2Span2Cap64p2_0
private def cap_Hlawka330_advB2Span2Cap64p2_1_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5395607/100000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p2_1_1_valid : cap_Hlawka330_advB2Span2Cap64p2_1_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p2_1_1) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p2_1_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(19915681/50000000:ℚ),(863841/4000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p2_1_4_valid : cap_Hlawka330_advB2Span2Cap64p2_1_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p2_1_4) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p2_1 : ChartReplay 128 26 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 4742747132863561401940511604821619921203553002872563192166528282818084862427237838511375889260745663648860143941729734808926080155992488766068038085811758661105552744383006608390158790838487960889938276548696733469292017238528086657240549131511283027171766552265749256022077732484462249108346356751338538480951834808178863334429317450140597346494707744014410356082133251243063134210274652222160418297459162340624184707460590960706299770830566879787184021906776636941422920035388033882326003965516241526252205381749718405504916990081182790261547917861328546843834228190825278563540106109449761391082428296014606291291588722535169829444592235404246963870775040112714038230202 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p2_0_0,cap_Hlawka330_advB2Span2Cap64p2_1_1,cap_Hlawka330_advB2Span2Cap64p2_0_1,cap_Hlawka330_advB2Span2Cap64p2_0_2,cap_Hlawka330_advB2Span2Cap64p2_1_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p2_1_0 : ReplayLeaf 26 5 := (decodeReplayLeaf 16 2790380670481895404221367314897582206762145731656556529662822728544192309460374982107728336020770808284177858463345569659846057704528640412831938759030700207834331465184229031024164767638820377119344889564441968541488090914521756909373885485875456 (-439637036042067/100000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_1_1 : ReplayLeaf 26 5 := (decodeReplayLeaf 16 2482349373484254757432897056850978748796446359883246564924983459447528898815970360926032382607044699427205985926553518598041367104880535006200703751344320330401594897151722581646839956338651705591928784134164405513508854897294564773248016266788994 (-13306348420591449/3125000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_1_2 : ReplayLeaf 26 5 := (decodeReplayLeaf 16 2628900687740627682429810830085513533108318459470138935880214934991189128933582668642509969578294527993151134246021121959596968127807483820959293033957280005613517183945986668958160113901068322013577913488827741771500213949503263535797610883776768 (-216575240230823844669/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_1_3 : ReplayLeaf 26 5 := (decodeReplayLeaf 16 2031619702460534041373947104036743490363134079128386686538333083054336687588032952864361950810628056976290089641329860817118427680876109694225884192439462888230515987877875504207813109861968749412067885731595264631648872566555697295849405375590530 (-209099282399895051/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_1_4 : ReplayLeaf 26 5 := (decodeReplayLeaf 16 2625178268683472741897154181607598813428847389764529300223480114354458999483872031322520619994029964111726286202438301935978010449715213888259503227768415488138240561960833894757417169485228254834791520106750854964244073358943483508628186906497284 (-216564679828479106797/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_1_5 : ReplayLeaf 26 5 := (decodeReplayLeaf 16 1985941824028522721065986520591616187549162442971969951934534197283388140085671443107404170311730717157972970451509163231126626905033910258520655850712429111108270715155845596595467299961621845654189649444012981784896460376214608371334878909104388 (-209451901626116113971/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_1_6 : ReplayLeaf 26 5 := (decodeReplayLeaf 12 6493188583920455548734201565352450374893828933193216284313381961350008869406100155581843197797568214470055401105683647348648114192041313041578126025801587790518669784983774199106961668 (-2185178495315670089691/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p2_1 : ChartTree 26 5 :=
  .split 0 false
    (.split 1 false
      (.split 0 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p2_1_0)
        (.leaf leaf_Hlawka330_advB2Span2Cap64p2_1_1))
      (.split 0 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p2_1_2)
        (.leaf leaf_Hlawka330_advB2Span2Cap64p2_1_3)))
    (.split 1 false
      (.split 1 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p2_1_4)
        (.leaf leaf_Hlawka330_advB2Span2Cap64p2_1_5))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p2_1_6))

private theorem support_Hlawka330_advB2Span2Cap64p2_1 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p2_1.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p2_1_0_valid : leaf_Hlawka330_advB2Span2Cap64p2_1_0.Valid model_Hlawka330_advB2Span2Cap64p2_1 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p2_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_1_1_valid : leaf_Hlawka330_advB2Span2Cap64p2_1_1.Valid model_Hlawka330_advB2Span2Cap64p2_1 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p2_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_1_2_valid : leaf_Hlawka330_advB2Span2Cap64p2_1_2.Valid model_Hlawka330_advB2Span2Cap64p2_1 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p2_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_1_3_valid : leaf_Hlawka330_advB2Span2Cap64p2_1_3.Valid model_Hlawka330_advB2Span2Cap64p2_1 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p2_1_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_1_4_valid : leaf_Hlawka330_advB2Span2Cap64p2_1_4.Valid model_Hlawka330_advB2Span2Cap64p2_1 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p2_1_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_1_5_valid : leaf_Hlawka330_advB2Span2Cap64p2_1_5.Valid model_Hlawka330_advB2Span2Cap64p2_1 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p2_1_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_1_6_valid : leaf_Hlawka330_advB2Span2Cap64p2_1_6.Valid model_Hlawka330_advB2Span2Cap64p2_1 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p2_1_6 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p2_1 : tree_Hlawka330_advB2Span2Cap64p2_1.Valid model_Hlawka330_advB2Span2Cap64p2_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p2_1_0_valid,leaf_Hlawka330_advB2Span2Cap64p2_1_1_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p2_1_2_valid,leaf_Hlawka330_advB2Span2Cap64p2_1_3_valid⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p2_1_4_valid,leaf_Hlawka330_advB2Span2Cap64p2_1_5_valid⟩,leaf_Hlawka330_advB2Span2Cap64p2_1_6_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p2_1 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p2_1.orders model_Hlawka330_advB2Span2Cap64p2_1.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p2_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p2_1.orders model_Hlawka330_advB2Span2Cap64p2_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p2_1.orders model_Hlawka330_advB2Span2Cap64p2_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p2_1.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p2_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p2_1_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p2_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p2_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p2_1_4_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p2_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p2_1.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p2_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p2_1.signs i (model_Hlawka330_advB2Span2Cap64p2_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p2_1 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p2_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p2_1 valid_Hlawka330_advB2Span2Cap64p2_1
private def cap_Hlawka330_advB2Span2Cap64p2_2_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(863841/4000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p2_2_4_valid : cap_Hlawka330_advB2Span2Cap64p2_2_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p2_2_4) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p2_2 : ChartReplay 128 28 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 32357912663422272491029664888098610609826691110751873706711251309594447883428314724969440527135388934406815064741057523193012042232254038554735875500836892266649130709058561131692254982820818565064260289276381922412027894535113419340081319842998887790515574822244836551707737156840820947896289651322957885236378325952632131859481731435616632347645810834031019285255590792328127296388944245071821741218856100466513025117952671173878221910231251373371360773146118052942798139878155935200605526048649116277261157111345630532056958260955712827059943582171167664220945023364683470258371384451283369002177674772511230453474588435423303713482125992829010200570414787211538663680484268225721325369371369786796813289827143468627527185 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p2_0_0,cap_Hlawka330_advB2Span2Cap64p2_1_1,cap_Hlawka330_advB2Span2Cap64p2_0_3,cap_Hlawka330_advB2Span2Cap64p2_1_4,cap_Hlawka330_advB2Span2Cap64p2_2_4,cap_Hlawka330_advB2Span2Cap64p2_0_2,cap_Hlawka330_advB2Span2Cap64p2_0_1]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p2_2_0 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 2719201127132923005229595565894815276659259812167492651841368228734949036186569210428779523744663156186386205142994927976280589900420805850301812230214555731458645099748031348791988691867484641133337788696833236338766227767369289307375181764165888 (-219490163863921293/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_2_1 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 2394722573457162604193936549834675636570582594161384938771214557275421357391246120394868135052769902273351533838972091379522995115721286922253807058446936635515372619319110938240388316252425681907699726027084661714621312876825015064128402984235266 (-1080510922828278621249/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_2_2 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 2616477994523653097943940080382660242904662474657957690780804250909193556419518087704983422236119092817359432737127783589118853718777028484245778351114668105911714067381763596092469437526178439624928882114866145002299718931067480525498469070602496 (-216496296798445257/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_2_3 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 2062036631704057255935546001354784684891467826791566235262246175132564721495307285912416815349206022207809628266735179138314001021568374567768966272321833863857494139482786192882949881727360425933747364196528307192278187402879403695633601611575425 (-1056510625059269442303/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_2_4 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 2692251539347565779833091556572068115544581309045691962554870914875802194615148555160174646753416751587124233920994656402082702092517756671163748552862536335402473845332571036301698289897818582020809437238740380227550154480989567390269505311015172 (-43141196461664013/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_2_5 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 1968667056340509716632911232438395716580685503203652238401491675825088459064621429581487598534173708379020939008659150728099988938170913251934880712944874774203055389979482222641749032646002963867901540764195054630201681490933839654515376251142404 (-1309050196693118853/312500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_2_6 : ReplayLeaf 28 7 := (decodeReplayLeaf 12 5625122982929044006169416457272413860276206686748406731329875933447904743275582290167171903449214260753246233646348475740553444814335288667673471894391263376154690967642471930797687044 (-5462626662472572213/1250000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p2_2 : ChartTree 28 7 :=
  .split 0 true
    (.split 1 false
      (.split 0 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p2_2_0)
        (.leaf leaf_Hlawka330_advB2Span2Cap64p2_2_1))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p2_2_2)
        (.leaf leaf_Hlawka330_advB2Span2Cap64p2_2_3)))
    (.split 1 false
      (.split 1 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p2_2_4)
        (.leaf leaf_Hlawka330_advB2Span2Cap64p2_2_5))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p2_2_6))

private theorem support_Hlawka330_advB2Span2Cap64p2_2 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p2_2.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p2_2_0_valid : leaf_Hlawka330_advB2Span2Cap64p2_2_0.Valid model_Hlawka330_advB2Span2Cap64p2_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p2_2_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_2_1_valid : leaf_Hlawka330_advB2Span2Cap64p2_2_1.Valid model_Hlawka330_advB2Span2Cap64p2_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p2_2_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_2_2_valid : leaf_Hlawka330_advB2Span2Cap64p2_2_2.Valid model_Hlawka330_advB2Span2Cap64p2_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p2_2_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_2_3_valid : leaf_Hlawka330_advB2Span2Cap64p2_2_3.Valid model_Hlawka330_advB2Span2Cap64p2_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p2_2_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_2_4_valid : leaf_Hlawka330_advB2Span2Cap64p2_2_4.Valid model_Hlawka330_advB2Span2Cap64p2_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p2_2_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_2_5_valid : leaf_Hlawka330_advB2Span2Cap64p2_2_5.Valid model_Hlawka330_advB2Span2Cap64p2_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p2_2_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_2_6_valid : leaf_Hlawka330_advB2Span2Cap64p2_2_6.Valid model_Hlawka330_advB2Span2Cap64p2_2 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_2) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p2_2_6 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p2_2 : tree_Hlawka330_advB2Span2Cap64p2_2.Valid model_Hlawka330_advB2Span2Cap64p2_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p2_2_0_valid,leaf_Hlawka330_advB2Span2Cap64p2_2_1_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p2_2_2_valid,leaf_Hlawka330_advB2Span2Cap64p2_2_3_valid⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p2_2_4_valid,leaf_Hlawka330_advB2Span2Cap64p2_2_5_valid⟩,leaf_Hlawka330_advB2Span2Cap64p2_2_6_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p2_2 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p2_2.orders model_Hlawka330_advB2Span2Cap64p2_2.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p2_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p2_2.orders model_Hlawka330_advB2Span2Cap64p2_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p2_2.orders model_Hlawka330_advB2Span2Cap64p2_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p2_2.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p2_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p2_1_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p2_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p2_1_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p2_2_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p2_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p2_0_1_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p2_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p2_2.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p2_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p2_2.signs i (model_Hlawka330_advB2Span2Cap64p2_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p2_2 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p2_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p2_2 valid_Hlawka330_advB2Span2Cap64p2_2
private def model_Hlawka330_advB2Span2Cap64p2_3 : ChartReplay 128 70 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,true,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 762918507914611643727835962244781422387634840840386533043306287336726869415478865389113472954782579968176548952208982415586188860204397280547169772527486308881196595948261755975054877120836432452839843449664429154414995712480948812627567142272927606662962211118633469037482171971518778491047977012545761415676551075386522965016356638162145181545189983508031678308577924134067640235051738339664270136465724683022996943380913339767322925716839190250870556823374244586570492098906634429010546143401467068481194930733870024076943640101608959225226411599045349652807776927673633029806105436946321146380599136060408484040576078486579623404972524241105870253013257073108388114828183148061362087823052787515639435666021261569152540939292037268558201107783477717669127155819715798891444696893378772676895017285870623025212134203403683951731105751494085511189473547760150852190417727253078254859793064653270725941929390123736578077959720616596245208221950576313457565808895733874437473924962134347862581288339641719184448382343055747079247816802798074949584686037072072035275570789554202363483268236709951657841471478940122180199364944691504193048914972356302658922230827219491460844851610802840540750146629169474986585610259713576615473019196460661654932701806663411243254603988550928226333458187378450835132432865939792078131336890588161792310332235806754177044235509827685742856374220636911356932190534568941945584699091852909068722226285871088034474912369041189113961594101843490655251645903566676037413478558505076010426739257369853015488480857290028817577933059299583795007457375071543031273103955417245725840339943653415176401719391747754751476107568742770977826389390526247703967703127792600829620716691004527115705097261955390130012026329466827321053128704020184850268642845309821881490038767071332931196590528530 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p2_0_0,cap_Hlawka330_advB2Span2Cap64p2_0_2,cap_Hlawka330_advB2Span2Cap64p2_1_1,cap_Hlawka330_advB2Span2Cap64p2_0_1,cap_Hlawka330_advB2Span2Cap64p2_0_3,cap_Hlawka330_advB2Span2Cap64p2_0_4,cap_Hlawka330_advB2Span2Cap64p2_2_4,cap_Hlawka330_advB2Span2Cap64p2_1_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p2_3_0 : ReplayLeaf 70 8 := (decodeReplayLeaf 12 4690221599632146561033823947723433175557368012232557975123318195931268301493783941435332898494332770099905574216451862895775387630925702121598627151187235175263532150539259830343237888 (-2168246869861408110357/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_3_1 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 441172531680924925156030583334746515623020865763787508239557326747740140551449373876836934967789807509883356689415032582765975980713893277626193609476768130795385926052829269817590784199958828011082655231877511838362804880727558319674241474121857 (-213579741124282449/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_3_2 : ReplayLeaf 70 8 := (decodeReplayLeaf 15 71654886582486319770123568697244714121047408929621792414656262387622616850537771536669508806751559514791516250935397764930869972908462159710247377252616437216543732940814561954801004264961911457717421228736996921680138668388892930 (-2738960127891741699/625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_3_3 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 318900343570334026053742287800548859070065154585469502797046407769109045198614425662867767818974432062195114895973456961449934293786648525956374729358611941842043881741473312535909570344469688891244473370044699233881985286062164257423915507712260 (-439716971324359196613/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_3_4 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 574725671818447663833649428887540643547502180030778986297179103274411077867702406378573031933193866484849613457912017773876718861655316025717124670993776396407479890942302731540964885052995618632793425956127690036504748923462413345705807574401284 (-104683416820116501/25000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_3_5 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 2988546245347670958524014308891212914102032943915235607245601720654954026956765091375438027033398404069514397555861743361865299365380719554708023809641542764584976821836346325898773930606612200059139769220174600116482915455236885903889663249547525 (-273343011220787068821/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_3_6 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 1005946295427445158416338537523266238516842982624793514646111895747760625438633836447797168726985099264497620808118205736442973754397887193105493874804375504260910415872766228163311877627647299578449908090233634312459766391791601847971713472815365 (-551882785347319483023/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_3_7 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 69878551939062505302858038978575851691032576784616084070183076635343114960712475906429448402466102267562411764097789898249308561377808417395068346018994391256520405695140923171073665033575172316706138395385847528395668202572398492888052860842245 (-530244814523415672441/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_3_8 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 1283346296936317978029928695578489611417454938753676959282970715215110645589149365834293232668922954708965073395874344675310683862813454132136558238401787812437935956751623839017733057628737157792704139802670960520860310335143728788333391642497285 (-441450912309810189459/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_3_9 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 318900343570334790314738940948962716451042093628518370661685220862978636751757151000196747068992154201389766456710547628738352969504466662303534775451107873823032258892991735232070497693982638204871792003063884998395668264603039787192494228242560 (-2198673957967602860637/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_3_10 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 613951725348020613615521042341871224001999805537288875335687761832583060922478133709900034528893697943602561949861995029181219164616356081315271777546836519165771204146711626240403493814226349317199200776603762271747058992765808092599589777145986 (-418622793999770607/100000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_3_11 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 736152727195154079637559813985295938147588239247552006845277548374079808947703642355118017163683368155433336225883153909161934243084756084562121071427777708755123435381922467302511008877814939019818041436269757532984737369575908088169788181504263 (-110302327128986184183/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_3_12 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 2842142434863694097631832672282803000743576920193420899961365676049892939775639865594114535945133863070571626451328708397066751772022710880395502252220101075556113247864264479142283970545558027673892246641990606245564436676685220707206803823227136 (-2184540528270139296597/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_3_13 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 1036102755357183449304556192097770686602632126431394462720986883947556398743355146129452248678885958043593141886818826979467678848012778816722730724651091779856672065922502137048158236039345194511662064833552696800296984873109745141898778094612736 (-2207626413042856697031/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_3_14 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 1388812015138148813697568220940643831377435837451456195647949750827559353161951613884642844247000280058487554135998603735826533670012501572925215898266260989574197910050267553193738419075457170334642546512185703030188211356620998709393065112887426 (-441332731980605109999/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_3_15 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 1861861588176297502185402055177191904294158282021995594173784190532401834569705656528990910427862272804094226054133287954018967997409033581076747319090845106089365509854710871631489988458466364710467944486030757674822589769988552149691076934004864 (-2164437196084747949739/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_3_16 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 119573388128257039679633480463766464518327946643827428159670076221785253530844599603345482492488665111884177012474345438368618633267059074939697622373826463028312547035700411683674241825947795929894714122782024661709392088532629192567893562941570 (-84838913074408004763/20000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p2_3_17 : ReplayLeaf 70 8 := (decodeReplayLeaf 12 10660287484715270520685523987945938133494765416635444687305309569002825773571474192095020930118178773183253956018945399047805813586937249648468097311961890598471166028213370314001154309 (-10625669330891555877/2500000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p2_3 : ChartTree 70 8 :=
  .split 1 false
    (.split 0 false
      (.split 1 true
        (.split 0 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p2_3_0)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p2_3_1))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p2_3_2))
      (.split 0 true
        (.split 1 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p2_3_3)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p2_3_4))
        (.split 2 true
          (.split 1 true
            (.split 2 false
              (.leaf leaf_Hlawka330_advB2Span2Cap64p2_3_5)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p2_3_6))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p2_3_7))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p2_3_8))))
    (.split 1 true
      (.split 0 false
        (.split 0 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p2_3_9)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p2_3_10))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p2_3_11))
      (.split 0 true
        (.split 0 false
          (.split 2 true
            (.split 2 false
              (.leaf leaf_Hlawka330_advB2Span2Cap64p2_3_12)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p2_3_13))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p2_3_14))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p2_3_15))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p2_3_16)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p2_3_17))))

private theorem support_Hlawka330_advB2Span2Cap64p2_3 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p2_3.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p2_3_0_valid : leaf_Hlawka330_advB2Span2Cap64p2_3_0.Valid model_Hlawka330_advB2Span2Cap64p2_3 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p2_3_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_3_1_valid : leaf_Hlawka330_advB2Span2Cap64p2_3_1.Valid model_Hlawka330_advB2Span2Cap64p2_3 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p2_3_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_3_2_valid : leaf_Hlawka330_advB2Span2Cap64p2_3_2.Valid model_Hlawka330_advB2Span2Cap64p2_3 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p2_3_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_3_3_valid : leaf_Hlawka330_advB2Span2Cap64p2_3_3.Valid model_Hlawka330_advB2Span2Cap64p2_3 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p2_3_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_3_4_valid : leaf_Hlawka330_advB2Span2Cap64p2_3_4.Valid model_Hlawka330_advB2Span2Cap64p2_3 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p2_3_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_3_5_valid : leaf_Hlawka330_advB2Span2Cap64p2_3_5.Valid model_Hlawka330_advB2Span2Cap64p2_3 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p2_3_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_3_6_valid : leaf_Hlawka330_advB2Span2Cap64p2_3_6.Valid model_Hlawka330_advB2Span2Cap64p2_3 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p2_3_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_3_7_valid : leaf_Hlawka330_advB2Span2Cap64p2_3_7.Valid model_Hlawka330_advB2Span2Cap64p2_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p2_3_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_3_8_valid : leaf_Hlawka330_advB2Span2Cap64p2_3_8.Valid model_Hlawka330_advB2Span2Cap64p2_3 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p2_3_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_3_9_valid : leaf_Hlawka330_advB2Span2Cap64p2_3_9.Valid model_Hlawka330_advB2Span2Cap64p2_3 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false).bisect 0 false false).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p2_3_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_3_10_valid : leaf_Hlawka330_advB2Span2Cap64p2_3_10.Valid model_Hlawka330_advB2Span2Cap64p2_3 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p2_3_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_3_11_valid : leaf_Hlawka330_advB2Span2Cap64p2_3_11.Valid model_Hlawka330_advB2Span2Cap64p2_3 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p2_3_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_3_12_valid : leaf_Hlawka330_advB2Span2Cap64p2_3_12.Valid model_Hlawka330_advB2Span2Cap64p2_3 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p2_3_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_3_13_valid : leaf_Hlawka330_advB2Span2Cap64p2_3_13.Valid model_Hlawka330_advB2Span2Cap64p2_3 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p2_3_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_3_14_valid : leaf_Hlawka330_advB2Span2Cap64p2_3_14.Valid model_Hlawka330_advB2Span2Cap64p2_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p2_3_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_3_15_valid : leaf_Hlawka330_advB2Span2Cap64p2_3_15.Valid model_Hlawka330_advB2Span2Cap64p2_3 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p2_3_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_3_16_valid : leaf_Hlawka330_advB2Span2Cap64p2_3_16.Valid model_Hlawka330_advB2Span2Cap64p2_3 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p2_3_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p2_3_17_valid : leaf_Hlawka330_advB2Span2Cap64p2_3_17.Valid model_Hlawka330_advB2Span2Cap64p2_3 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p2_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p2_3_17 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p2_3 : tree_Hlawka330_advB2Span2Cap64p2_3.Valid model_Hlawka330_advB2Span2Cap64p2_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p2_3_0_valid,leaf_Hlawka330_advB2Span2Cap64p2_3_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p2_3_2_valid⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p2_3_3_valid,leaf_Hlawka330_advB2Span2Cap64p2_3_4_valid⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p2_3_5_valid,leaf_Hlawka330_advB2Span2Cap64p2_3_6_valid⟩,leaf_Hlawka330_advB2Span2Cap64p2_3_7_valid⟩,leaf_Hlawka330_advB2Span2Cap64p2_3_8_valid⟩⟩⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p2_3_9_valid,leaf_Hlawka330_advB2Span2Cap64p2_3_10_valid⟩,leaf_Hlawka330_advB2Span2Cap64p2_3_11_valid⟩,⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p2_3_12_valid,leaf_Hlawka330_advB2Span2Cap64p2_3_13_valid⟩,leaf_Hlawka330_advB2Span2Cap64p2_3_14_valid⟩,leaf_Hlawka330_advB2Span2Cap64p2_3_15_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p2_3_16_valid,leaf_Hlawka330_advB2Span2Cap64p2_3_17_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p2_3 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p2_3.orders model_Hlawka330_advB2Span2Cap64p2_3.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p2_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p2_3.orders model_Hlawka330_advB2Span2Cap64p2_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p2_3.orders model_Hlawka330_advB2Span2Cap64p2_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p2_3.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p2_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p2_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p2_1_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p2_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p2_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p2_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p2_2_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p2_1_4_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p2_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p2_3.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p2_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p2_3.signs i (model_Hlawka330_advB2Span2Cap64p2_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p2_3 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p2_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p2_3 valid_Hlawka330_advB2Span2Cap64p2_3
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
    let O : Fin 4 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,2,0]]]
    let S : Fin 4 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![true,false,false]],![![true,true,true],![true,true,true],![false,false,true]],![![true,true,true],![true,true,true],![false,false,false]],![![true,true,true],![true,true,true],![true,true,true]]]
    OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p2_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p2_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p2_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p2_3 p ha hb X h

#print axioms solution
