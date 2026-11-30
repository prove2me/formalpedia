-- Prove2me | solution 1 for Hlawka330.advB2Span2Cap64p22
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:48:57.911732+00:00
-- url     : https://prove2.me/submissions/b3f0d3c7-7888-44b7-8f7c-bb1e2a5cfd16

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
private def cap_Hlawka330_advB2Span2Cap64p22_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5395607/100000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p22_0_0_valid : cap_Hlawka330_advB2Span2Cap64p22_0_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p22_0_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p22_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5395607/100000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p22_0_1_valid : cap_Hlawka330_advB2Span2Cap64p22_0_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p22_0_1) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p22_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(1268841/25000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p22_0_2_valid : cap_Hlawka330_advB2Span2Cap64p22_0_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p22_0_2) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p22_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(19915681/50000000:ℚ),(863841/4000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p22_0_3_valid : cap_Hlawka330_advB2Span2Cap64p22_0_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p22_0_3) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p22_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(19915681/50000000:ℚ),(1268841/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p22_0_4_valid : cap_Hlawka330_advB2Span2Cap64p22_0_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p22_0_4) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p22_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3355939925491/5000000000000:ℚ),(38116687/100000000:ℚ),(38116687/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p22_0_5_valid : cap_Hlawka330_advB2Span2Cap64p22_0_5.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p22_0_5) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p22_0 : ChartReplay 128 91 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 2388882874666221892674073060409219810174569509167861226960845755562238621590754713400460642242908692179433258194735637325107741934248600106369333611783508365303897087121760172548194823328109987761693331698213806662805041513575716619771251872216454034590257455692511881781776644293176400904803249961812519110907584290215636098184353280842024725238535870198787028438628350036908913428535431612649704318526307296782921847908509102454435298214561892597083968245731792627338718367611902051078676030701415726128580863608453041259162448748448083602134271710372154351502888481712006986742007154627714391944060306165956634091927871557281243052106723474880303198266347746380871718270204005397231978299188993078943863059452218189806852885895604242505446185870410048527817107988072486360825210083684310111432750102097266114024478299722135552592266344772617794416910884921235664179236838814027927855401799323519493786031768767832516746154490340400543436327097333733380302336061484760843344995512586443033966576739843680254299387932654435851839594706319572540927654871739495744028402662021705841361613191290875187840023551001858813606587452679737647544977502697871667678163536421923525623211512767286499698908251597227754076037394168433771072227422497081261866001005562649157434101110708659601032541491645464370304402071883303752763687512439718020678227760944605879244626326291031509951983164910412764363149831629694324314908752760307649389186985562001701274859766145769838841198292813144779744677057892398998757611539119197108940542284307687890436689629409444293282704175881124625555038554544262800916365090437261466399482752164201328526823247645786442737059310974436009091491183973896943244598684705406654371249949527127032609178927032169224353739881560554128243147692190876088595566897770798641500944152649193750215065551133089570247836589786121902803097194640989737112950151109376667782687874376042242521918360982962699904519521080523213784844138274391148244732327553638335953384817205374028878089976488800206962290067817721917579979690698363105002793354778419264660840824015461316009573374647128744766738222901698753500130687244927027821665647929079317714067848941716255647874828556050824009572048410761693675567570868637210481027535341800568387655559970902451095681500436057826567140363373248069454264208238646146378407988678846882315196914336572114535744143075035 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p22_0_0,cap_Hlawka330_advB2Span2Cap64p22_0_1,cap_Hlawka330_advB2Span2Cap64p22_0_2,cap_Hlawka330_advB2Span2Cap64p22_0_3,cap_Hlawka330_advB2Span2Cap64p22_0_4,cap_Hlawka330_advB2Span2Cap64p22_0_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p22_0_0 : ReplayLeaf 91 6 := (decodeReplayLeaf 16 471671795274534737892924270359676662081967470421592158175222561881345198906423022850939444492685620180307385223672200580156097188633799919418368787848829298828349515379920422803388159532818160861589440948270688019608542542462402828744920160207104 (-10771138446596193093/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_0_1 : ReplayLeaf 91 6 := (decodeReplayLeaf 16 2418695882581630351184053596731536934826444070830170201521207820850155858327915114269474836666232688127343957676010286807763682013752049731442260157680657795354030585516956862322226559348037655529210136051303294975892682551031795316287975336149122 (-211918651553241021/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_0_2 : ReplayLeaf 91 6 := (decodeReplayLeaf 16 1578398720591259647764836390847653661924023494637645052729318254677638593161870605171772797857189961568687649428791540613230131853934482756529546375611804327656420000501590262014826416374147870757444634665501707858743641864120344302470943865241857 (-2149405660396389339/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_0_3 : ReplayLeaf 91 6 := (decodeReplayLeaf 16 2307658960180334712067915093300013443976441685304539252662066968497291666307426609808705963694989134296144261499597558632087456507184999287880544900764170202486181580733131051617114953251876274307028691679652210177630032644271365434926049372078339 (-2201571969213646565523/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_0_4 : ReplayLeaf 91 6 := (decodeReplayLeaf 16 2600142817791254647722533815550229916940109572319898964242871235776658153935638798396420954415898990206415311712130651204188547551739558450363315262803018574649105487523822186356760458418189977562420102122762400436897923675293332811598533755064448 (-105381370305200703/25000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_0_5 : ReplayLeaf 91 6 := (decodeReplayLeaf 16 2573225892857846539648425852290563016837190671004792442761012751964091108366120089024194522086003775919946085124688156888535514292193679940380948949980784338064374918735812785949705309420014493397527772605320105166775271430814391175489844931920384 (-2206170303957985689027/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_0_6 : ReplayLeaf 91 6 := (decodeReplayLeaf 16 2863840231969079170516536293565215690513828952012029991883292375648224311410911644361867700104018856621390551029307239206644613061160979897387404262447446655290298427405371535695889481272178737252696339539102483310382647155133185011473101648765062 (-2127374068165884704847/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_0_7 : ReplayLeaf 91 6 := (decodeReplayLeaf 16 1737683467955952146687645824638846196204746842876058403982320101010123364310162170693252053570950102095440569924631147510032115698653901733064978304363044723294443158839729279411553053982996035630240037093851877638366748609366008771018849380663553 (-273442293225059675229/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_0_8 : ReplayLeaf 91 6 := (decodeReplayLeaf 16 2375057244454168204487005692009916568068319238506067852681001590586391089928815205842812295973668297687731376405576506381062657970596767110033436009345411555280801432702826520657598011422432186617074122912309855099491271224116378453105019288428675 (-214788872298038811/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_0_9 : ReplayLeaf 91 6 := (decodeReplayLeaf 16 1220349423126813176121051656398218593143889862804578199406765467339794440766689660780184469836360256436601064417939099515803343897567649160597627191147664264888112105091982443822808235826555946952324627673542756451750743459011216331077442288939269 (-2198816820831192927663/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_0_10 : ReplayLeaf 91 6 := (decodeReplayLeaf 16 752725243566272953583155956813468611009676977215866405439036167374428770431249898080907959592783613084387082828588272159355514806276524542243527707212919945220711842150588061728022626436557899527821138954640227480306043559496637970919981150834821 (-2177105436907573110897/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_0_11 : ReplayLeaf 91 6 := (decodeReplayLeaf 16 2899685003101760037262006664989599102194524615825658700739354863191619599198395756341251009672048357381005135593512066281860793591909937631161561790302818482050313606297829488988813631229002545575782289394162121285043057303069802282579378124030468 (-218098202716326687/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_0_12 : ReplayLeaf 91 6 := (decodeReplayLeaf 16 3714390351745669595521211334182902659850868100108750043275473869318664310767753936104899087446768453496033581834720354161967388660761321120226740524798327214192082861225137366888552468567398945409733409863892664610617269406415672434431703721116165 (-213905643460423749/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_0_13 : ReplayLeaf 91 6 := (decodeReplayLeaf 16 3711198482633761793755915490269984834456132809523347160863373238515528553038097240369627543078632045233901585218726409172677193480112494375578909295262069282476052765274175380393129653826899113772143666165330161822588396053585886959904328265433605 (-213721836111035361/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_0_14 : ReplayLeaf 91 6 := (decodeReplayLeaf 16 2858588441289107301985274870247411555724602094337485836380804457934988208891667162455479833509020520394397936087763303155789293395396106660039987346162613696879526861161894297769594280899523719399657405216759671503718734529356662769472292068459012 (-53242999130718489/12500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_0_15 : ReplayLeaf 91 6 := (decodeReplayLeaf 16 2891377282244744996246085310357811521555682845068700424033098874027374552561976424715341988390712896623491866546083012295454866235884263283390168933514284344615210342211127969029769026798255596033055992536514102226235550321478209005547338771923461 (-108608471113937949/25000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_0_16 : ReplayLeaf 91 6 := (decodeReplayLeaf 16 2267748315153342144813777296485557564965423542162019317208907968775756396726260634230584847963289959431305399330715142945676501820534089329652253870241461476968027090720838168673530646420175710496009693124861846060119097107053508882188742151307780 (-1096665142169263154541/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_0_17 : ReplayLeaf 91 6 := (decodeReplayLeaf 16 1601655921431341277871748462410732185694850795479627560788813138956387146352893392149588609616633144486704201191965984434810688123902414482333963562481553169469148742754848716355478935593930700897291150220120897080008707495953181438274730832482561 (-11034323938124254929/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_0_18 : ReplayLeaf 91 6 := (decodeReplayLeaf 16 2178666116788548421206240695895553383258236730896986540224304654224008545656109134655251444196281757560247118559018395979558546198602224803859550245139055473222451844235064378048246745166491364993007513846382613986326353567129665387441079704051972 (-547822807606038394251/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_0_19 : ReplayLeaf 91 6 := (decodeReplayLeaf 16 2085332277814852060819029168466388825729248782115150389317779183769129358514354365206299808341236107454384201457847263816055860658158867870527850367483984329376879589500463709405092820584758535272183728169234822148123684944978040621782358226612485 (-1097563856301565033869/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p22_0 : ChartTree 91 6 :=
  .split 1 false
    (.split 2 false
      (.split 0 false
        (.split 1 true
          (.split 0 true
            (.leaf leaf_Hlawka330_advB2Span2Cap64p22_0_0)
            (.leaf leaf_Hlawka330_advB2Span2Cap64p22_0_1))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p22_0_2))
        (.split 1 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p22_0_3)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p22_0_4)))
      (.split 2 true
        (.split 1 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p22_0_5)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p22_0_6))
        (.split 1 true
          (.split 0 false
            (.leaf leaf_Hlawka330_advB2Span2Cap64p22_0_7)
            (.split 0 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p22_0_8)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p22_0_9)))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p22_0_10))))
    (.split 2 false
      (.split 1 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p22_0_11)
        (.split 2 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p22_0_12)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p22_0_13)))
      (.split 2 true
        (.split 1 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p22_0_14)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p22_0_15))
        (.split 1 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p22_0_16)
          (.split 0 false
            (.leaf leaf_Hlawka330_advB2Span2Cap64p22_0_17)
            (.split 0 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p22_0_18)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p22_0_19))))))

private theorem support_Hlawka330_advB2Span2Cap64p22_0 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p22_0.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p22_0_0_valid : leaf_Hlawka330_advB2Span2Cap64p22_0_0.Valid model_Hlawka330_advB2Span2Cap64p22_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p22_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_0_1_valid : leaf_Hlawka330_advB2Span2Cap64p22_0_1.Valid model_Hlawka330_advB2Span2Cap64p22_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p22_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_0_2_valid : leaf_Hlawka330_advB2Span2Cap64p22_0_2.Valid model_Hlawka330_advB2Span2Cap64p22_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p22_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_0_3_valid : leaf_Hlawka330_advB2Span2Cap64p22_0_3.Valid model_Hlawka330_advB2Span2Cap64p22_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p22_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_0_4_valid : leaf_Hlawka330_advB2Span2Cap64p22_0_4.Valid model_Hlawka330_advB2Span2Cap64p22_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p22_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_0_5_valid : leaf_Hlawka330_advB2Span2Cap64p22_0_5.Valid model_Hlawka330_advB2Span2Cap64p22_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p22_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_0_6_valid : leaf_Hlawka330_advB2Span2Cap64p22_0_6.Valid model_Hlawka330_advB2Span2Cap64p22_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p22_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_0_7_valid : leaf_Hlawka330_advB2Span2Cap64p22_0_7.Valid model_Hlawka330_advB2Span2Cap64p22_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p22_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_0_8_valid : leaf_Hlawka330_advB2Span2Cap64p22_0_8.Valid model_Hlawka330_advB2Span2Cap64p22_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p22_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_0_9_valid : leaf_Hlawka330_advB2Span2Cap64p22_0_9.Valid model_Hlawka330_advB2Span2Cap64p22_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p22_0_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_0_10_valid : leaf_Hlawka330_advB2Span2Cap64p22_0_10.Valid model_Hlawka330_advB2Span2Cap64p22_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p22_0_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_0_11_valid : leaf_Hlawka330_advB2Span2Cap64p22_0_11.Valid model_Hlawka330_advB2Span2Cap64p22_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p22_0_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_0_12_valid : leaf_Hlawka330_advB2Span2Cap64p22_0_12.Valid model_Hlawka330_advB2Span2Cap64p22_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p22_0_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_0_13_valid : leaf_Hlawka330_advB2Span2Cap64p22_0_13.Valid model_Hlawka330_advB2Span2Cap64p22_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p22_0_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_0_14_valid : leaf_Hlawka330_advB2Span2Cap64p22_0_14.Valid model_Hlawka330_advB2Span2Cap64p22_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p22_0_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_0_15_valid : leaf_Hlawka330_advB2Span2Cap64p22_0_15.Valid model_Hlawka330_advB2Span2Cap64p22_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p22_0_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_0_16_valid : leaf_Hlawka330_advB2Span2Cap64p22_0_16.Valid model_Hlawka330_advB2Span2Cap64p22_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p22_0_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_0_17_valid : leaf_Hlawka330_advB2Span2Cap64p22_0_17.Valid model_Hlawka330_advB2Span2Cap64p22_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p22_0_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_0_18_valid : leaf_Hlawka330_advB2Span2Cap64p22_0_18.Valid model_Hlawka330_advB2Span2Cap64p22_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p22_0_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_0_19_valid : leaf_Hlawka330_advB2Span2Cap64p22_0_19.Valid model_Hlawka330_advB2Span2Cap64p22_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p22_0_19 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p22_0 : tree_Hlawka330_advB2Span2Cap64p22_0.Valid model_Hlawka330_advB2Span2Cap64p22_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p22_0_0_valid,leaf_Hlawka330_advB2Span2Cap64p22_0_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p22_0_2_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p22_0_3_valid,leaf_Hlawka330_advB2Span2Cap64p22_0_4_valid⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p22_0_5_valid,leaf_Hlawka330_advB2Span2Cap64p22_0_6_valid⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p22_0_7_valid,⟨leaf_Hlawka330_advB2Span2Cap64p22_0_8_valid,leaf_Hlawka330_advB2Span2Cap64p22_0_9_valid⟩⟩,leaf_Hlawka330_advB2Span2Cap64p22_0_10_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p22_0_11_valid,⟨leaf_Hlawka330_advB2Span2Cap64p22_0_12_valid,leaf_Hlawka330_advB2Span2Cap64p22_0_13_valid⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p22_0_14_valid,leaf_Hlawka330_advB2Span2Cap64p22_0_15_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p22_0_16_valid,⟨leaf_Hlawka330_advB2Span2Cap64p22_0_17_valid,⟨leaf_Hlawka330_advB2Span2Cap64p22_0_18_valid,leaf_Hlawka330_advB2Span2Cap64p22_0_19_valid⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p22_0 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p22_0.orders model_Hlawka330_advB2Span2Cap64p22_0.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p22_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p22_0.orders model_Hlawka330_advB2Span2Cap64p22_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p22_0.orders model_Hlawka330_advB2Span2Cap64p22_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p22_0.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p22_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p22_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p22_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p22_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p22_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p22_0_5_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p22_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p22_0.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p22_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p22_0.signs i (model_Hlawka330_advB2Span2Cap64p22_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p22_0 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p22_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p22_0 valid_Hlawka330_advB2Span2Cap64p22_0

private def model_Hlawka330_advB2Span2Cap64p22_1 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 80668647548276440106600724044126399257793999435325811867249076624736643562016 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p22_1_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 14 119749706091751694326465447580315614764445504244088105211680780011993329404942773388151658122795307985782197501340362212546376499822877012772399227856150362336295274715319486441789373849589480536224853397581879889920 (-11021220414206365167/2500000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p22_1 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p22_1_0

private theorem support_Hlawka330_advB2Span2Cap64p22_1 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p22_1.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p22_1_0_valid : leaf_Hlawka330_advB2Span2Cap64p22_1_0.Valid model_Hlawka330_advB2Span2Cap64p22_1 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_1) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p22_1_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p22_1 : tree_Hlawka330_advB2Span2Cap64p22_1.Valid model_Hlawka330_advB2Span2Cap64p22_1 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p22_1_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p22_1 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p22_1.orders model_Hlawka330_advB2Span2Cap64p22_1.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p22_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p22_1.orders model_Hlawka330_advB2Span2Cap64p22_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p22_1.orders model_Hlawka330_advB2Span2Cap64p22_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p22_1.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p22_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p22_1.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p22_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p22_1.signs i (model_Hlawka330_advB2Span2Cap64p22_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p22_1 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p22_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p22_1 valid_Hlawka330_advB2Span2Cap64p22_1

private def model_Hlawka330_advB2Span2Cap64p22_2 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 80668647548276440106600724044126399257793999435325811867249076624736643562016 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p22_2_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 14 119749706091751694326465447580315614764445504244088105211680779763017743077237227729479575548670480113337167584503424950781685368738720412470075224102993653077558367910590477180489152149369537827244087826199974301696 (-11021220434137667037/2500000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p22_2 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p22_2_0

private theorem support_Hlawka330_advB2Span2Cap64p22_2 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p22_2.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p22_2_0_valid : leaf_Hlawka330_advB2Span2Cap64p22_2_0.Valid model_Hlawka330_advB2Span2Cap64p22_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_2) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p22_2_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p22_2 : tree_Hlawka330_advB2Span2Cap64p22_2.Valid model_Hlawka330_advB2Span2Cap64p22_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p22_2_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p22_2 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p22_2.orders model_Hlawka330_advB2Span2Cap64p22_2.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p22_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p22_2.orders model_Hlawka330_advB2Span2Cap64p22_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p22_2.orders model_Hlawka330_advB2Span2Cap64p22_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p22_2.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p22_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p22_2.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p22_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p22_2.signs i (model_Hlawka330_advB2Span2Cap64p22_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p22_2 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p22_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p22_2 valid_Hlawka330_advB2Span2Cap64p22_2
private def cap_Hlawka330_advB2Span2Cap64p22_3_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p22_3_1_valid : cap_Hlawka330_advB2Span2Cap64p22_3_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p22_3_1) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p22_3 : ChartReplay 128 13 3 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 1419783787146227651498457926616813567063579235014520531644661530823112232333346555970480736816591706445306791118683470135381421473630075572964245151496902988131642422933176545977984914898720248209591489321913618362479911917308692395338020586358627559220245508809614361224918585350845313468497575126602677430192058980795543925169469416105 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p22_0_1,cap_Hlawka330_advB2Span2Cap64p22_3_1,cap_Hlawka330_advB2Span2Cap64p22_0_3]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p22_3_0 : ReplayLeaf 13 3 := (decodeReplayLeaf 16 2219836834214835649800689812393409085152420674575814216591077193092651700195425616780251446746988536232015218904369789987253110331362234734150118672928100581651186916707079447538527957927343368755845670370367883110125111731611194132804019022701312 (-2744357708883263019/625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_3_1 : ReplayLeaf 13 3 := (decodeReplayLeaf 16 1912787923281063911751471380801195113394653999554429116258529851725540925656943197995737591619014835604937095967793584599921400411191634602585595640424371518692609831101014429728227475460788649926972049780426400320869143220153392876074292112105729 (-219079464857013141/50000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p22_3 : ChartTree 13 3 :=
  .split 2 false
    (.leaf leaf_Hlawka330_advB2Span2Cap64p22_3_0)
    (.leaf leaf_Hlawka330_advB2Span2Cap64p22_3_1)

private theorem support_Hlawka330_advB2Span2Cap64p22_3 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p22_3.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p22_3_0_valid : leaf_Hlawka330_advB2Span2Cap64p22_3_0.Valid model_Hlawka330_advB2Span2Cap64p22_3 ((tailRatioRanges (1:ℚ)).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_3) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p22_3_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_3_1_valid : leaf_Hlawka330_advB2Span2Cap64p22_3_1.Valid model_Hlawka330_advB2Span2Cap64p22_3 ((tailRatioRanges (1:ℚ)).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_3) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p22_3_1 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p22_3 : tree_Hlawka330_advB2Span2Cap64p22_3.Valid model_Hlawka330_advB2Span2Cap64p22_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_Hlawka330_advB2Span2Cap64p22_3_0_valid,leaf_Hlawka330_advB2Span2Cap64p22_3_1_valid⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p22_3 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p22_3.orders model_Hlawka330_advB2Span2Cap64p22_3.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p22_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p22_3.orders model_Hlawka330_advB2Span2Cap64p22_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p22_3.orders model_Hlawka330_advB2Span2Cap64p22_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p22_3.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p22_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p22_3_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p22_0_3_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p22_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p22_3.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p22_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p22_3.signs i (model_Hlawka330_advB2Span2Cap64p22_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p22_3 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p22_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p22_3 valid_Hlawka330_advB2Span2Cap64p22_3

private def model_Hlawka330_advB2Span2Cap64p22_4 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 80668647548276440106600724044126399257793999435325812750013694105019246296016 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p22_4_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 14 120439658443816676151147469158616186326957081145259593231872853789173953393664637135285473131356617827583773422644346390991137063174575210408590867147351602886524671653983907890474858074107615071523849024100565569536 (-220424410086364946331/50000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p22_4 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p22_4_0

private theorem support_Hlawka330_advB2Span2Cap64p22_4 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p22_4.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p22_4_0_valid : leaf_Hlawka330_advB2Span2Cap64p22_4_0.Valid model_Hlawka330_advB2Span2Cap64p22_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_4) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p22_4_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p22_4 : tree_Hlawka330_advB2Span2Cap64p22_4.Valid model_Hlawka330_advB2Span2Cap64p22_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p22_4_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p22_4 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p22_4.orders model_Hlawka330_advB2Span2Cap64p22_4.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p22_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p22_4.orders model_Hlawka330_advB2Span2Cap64p22_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p22_4.orders model_Hlawka330_advB2Span2Cap64p22_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p22_4.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p22_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p22_4.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p22_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p22_4.signs i (model_Hlawka330_advB2Span2Cap64p22_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p22_4 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p22_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p22_4 valid_Hlawka330_advB2Span2Cap64p22_4
private def cap_Hlawka330_advB2Span2Cap64p22_5_6 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3630906925491/5000000000000:ℚ),(27118007/100000000:ℚ),(38116687/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p22_5_6_valid : cap_Hlawka330_advB2Span2Cap64p22_5_6.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p22_5_6) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(3760177059773/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(3760177059773/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p22_5_7 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(582070203489/1000000000000:ℚ),(24557683/50000000:ℚ),(6788577/20000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p22_5_7_valid : cap_Hlawka330_advB2Span2Cap64p22_5_7.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p22_5_7) (p:=(17/5:ℚ)) (caps:=![⟨(3760177059773/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(3760177059773/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p22_5 : ChartReplay 128 121 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 883742216097355125135207034946028949203355626762378514982186305553892006731681605241801325951525161209206365588384956969626215284287804941409707262029146538763021607174553633774289688147140494331755520190364488733698714345315962917416706901761284246645017047178147247602162399836558796556347705737956511827121627675917171757252605225315105749511355418077622308339931217411907646172450923423309579644265172038790072097080435805011949193169514449889465088385015747697570965064951702062564583975684839977032962745261082541620479268999973428075504145720906675888195759601211924607470883943040057800124126626996475602500976021902822629333491324034149574639439603625239346833684163903811496727012939782069406702015421135865185823360848112715356089767127345607782060859573876421272770642704154108294751973472702309396945174573581270577167502302110246103923251997321313831771616732333183980877011691830469102999709701368727431580413208748408708619421032328566985617107325099012779505530418025279989527474840784252383376955868321576976082875491418594391148314056396954365471777320444924708273231846139634603027829500700974821196530308292540624813818199297384262214788474203583064771585069234229956968289471665660208027080752385409182858435184480151815612516475598018989741456794315385364485065983062201951791462497568575908118518560544176536352578635664576192680484335840815008034803264425442104496572534743766864964365773204773497336313542231490626740239534283641649546813586685552500423874267603590276890846945324964864201001791103141887837018905132709455367612725081220430427096198116737995810479337837396291903801513422832167150805564332678449730089164842122130552999865046980368323351898591069198706897706705016196627892063170359928365720947452712571136244033753669022716349477303413901898903281327046946610863481256603123041343905384402498078738867126256735857345906071066609085222154592977855354283495801156569448257082523204734717347380727878684004111140342164054774073678867339696858164522761537931520777570330252281432303640779505536989712260067697411706756573883190396306943313802580341811598197601732963428914381691364697898306736947968009826168770495499491249596875585910200983483984185232594781271007134622161102553988524794138786095275978031529799969017699252798266880529021500035680609349644868947204132138794230013235495928162358326040188983440465332684049662514124743995770363831193755762765668597258221694849509317460285566196224813934008522704473752901119102889199202451245588361476694599797176688547546278370038910888220988206973628439590255442633048548711371499812373030669319463951852498116238716220989388115424547137871409027561100775442461730254592645782073209083432463467148550420554141389890814743245384758564234743625360491603598718277908040802218754315051583781419347573192259226928230528074126034335728069813811598341314769182789148778068308520029008387878396165475438642195855973899652139620284757241617687918665499872341037350565613448987058379657755864121452568837002363223813470288139102426799214751482119866348217476463777680135609800207711483555910938665773740749812633508262865949528805001012226799202782 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p22_0_0,cap_Hlawka330_advB2Span2Cap64p22_0_1,cap_Hlawka330_advB2Span2Cap64p22_0_2,cap_Hlawka330_advB2Span2Cap64p22_0_4,cap_Hlawka330_advB2Span2Cap64p22_0_3,cap_Hlawka330_advB2Span2Cap64p22_0_5,cap_Hlawka330_advB2Span2Cap64p22_5_6,cap_Hlawka330_advB2Span2Cap64p22_5_7]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p22_5_0 : ReplayLeaf 121 8 := (decodeReplayLeaf 16 511232317449938217811669888688405358174602627522721640250784460669549218085207384671141879726936742822761197010220852006289158474229956636591296780805684934622696786473318529523663520164411541545916874191217293063260641455550959791268286501945600 (-10774956463570081827/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_5_1 : ReplayLeaf 121 8 := (decodeReplayLeaf 16 1890406993306416436221998484700328334822324259314020876375558246500977444280681492300754885973655927956822197655169159532346968237241473962966177671527897522813618796498973835316695270563973949065475187033006956049093090110655581544218375160529026 (-5292703282571910687/1250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_5_2 : ReplayLeaf 121 8 := (decodeReplayLeaf 16 2337682372384591754637380289143767688421408854139011580025914803793276426238120585511791649123512947001563913127620691581260135026177199617843812560741898782106567019564828865602223839597049368730783285380822373571155979782962840858759444718616833 (-8707933458741789/2000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_5_3 : ReplayLeaf 121 8 := (decodeReplayLeaf 16 2162388425633702094948370903738859324396417936049236549837940126944316268370136423948732276269773159527699377895240393891259933022632166776961804526705290761910149411094207012638369034249546790871601546754580677207636395102559488049165661172596996 (-1100580933264737317089/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_5_4 : ReplayLeaf 121 8 := (decodeReplayLeaf 16 2370378069513620558857387473157883186209488751891339902086989748782577258208037001679723383343444446558998089608035105933124514441042515940429759418758270049119028315499019017546519536275285063607458779607711797907900092927900522452750144281968900 (-5273175221658373863/1250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_5_5 : ReplayLeaf 121 8 := (decodeReplayLeaf 16 364087237345862709087479356801751528626958349511693311495263387035450411742598034980570967946317627748449648791994139861912450271628387904604610293013718555473564895907961693776695832989409162582589901164721323856576493460676402653254315660988672 (-2163097090120942772889/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_5_6 : ReplayLeaf 121 8 := (decodeReplayLeaf 16 1154149610259564126714570016076742715232071605859728118848678179589672087266362759490969878723291108705674129925507120042855292209105796960332247177536210971628972295395161382859974714692634506377986672203167903047930804255013249734167523463082114 (-2125942174368262149429/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_5_7 : ReplayLeaf 121 8 := (decodeReplayLeaf 16 2410141341002872970334112866150727535582533048080711375367764985000268014125298938389661250870082620992147190201360863160971661222745518233824307880532959313203208306071100415988916362466127631899939135207337705913649073366968657906068920170926340 (-549163689641144203617/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_5_8 : ReplayLeaf 121 8 := (decodeReplayLeaf 16 2472113815048195758383142113549123471063884708927438198388435691038529389358281953771890367567054233829777705955086078231939731930164012946701573983409157407533692004356533289429689388399643968021051097635497854586400042774545080956302871076020359 (-2169222546398689049121/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_5_9 : ReplayLeaf 121 8 := (decodeReplayLeaf 16 340885933220519656947043248448257746095996513862528893066457967312517997772166489208856931230946718272895002893691051093518878448813242762983738078292764144190941719969872953418265678249065257119698682689492583059696562607446781618474023718506752 (-216121926615940046133/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_5_10 : ReplayLeaf 121 8 := (decodeReplayLeaf 16 1717122671499098951896303847877949560344583908503032241834630239193939222277912269271536320702480858969288156822889690567682985388464594764249242364219479556993801667802859912515833455541738593123067284559525781566285263954177113113327316615667843 (-2168597628646922809383/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_5_11 : ReplayLeaf 121 8 := (decodeReplayLeaf 16 684725900303951167870336251892763867841758907700806424393039336119646586444083346926587726372776468874635734402532128142153735331669350691101835195017883288370425646027375144324189587363496212517961123310459696283734735758825145910358789703790721 (-429397404624373441143/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_5_12 : ReplayLeaf 121 8 := (decodeReplayLeaf 16 1267515154373024065710503412462762046257760515962392666072664011658168588665684163806409613837403131696097546250602714315515038967970116074439777791471304292780344053669836729182221922534205739350618628253163343856045077789442316235601925932028165 (-2200960906658320374639/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_5_13 : ReplayLeaf 121 8 := (decodeReplayLeaf 16 1316610572530405901581105468288951987361764067763062635582441463945095990650094974549026611128132091169153830234364649515924460746304335136039058990498378102019560813243887360776223446701556131499368986577626440807808591222035071108609242301923843 (-2207486158298599298001/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_5_14 : ReplayLeaf 121 8 := (decodeReplayLeaf 16 1463128208104506754536181309998061738312898437520300574871591305469593967446987739398877854485782603385902136350905272343357369285643026828264035595290224480609281413465712201543250614093953853408116711924981943127002895487090025298409322091184261 (-108473842964215113/25000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_5_15 : ReplayLeaf 121 8 := (decodeReplayLeaf 16 3639619691920620977996937671723358358556288794581436096149474138537201181705412041962401497874660946502745865312890819329755868934297286381899509542976949301827561596911699918870775347592438936026462392451139805391472513580984155322754723986473477 (-8586049196195277/2000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_5_16 : ReplayLeaf 121 8 := (decodeReplayLeaf 16 3635505162358494808879190701175936029024092403827035697102827957500895813174984935584376813088275296658555082592727761215253131193911435502696801218719929419924035324407999689997984577760187924446630961079567335238871721147537555648441592573264389 (-107231552003360403/25000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_5_17 : ReplayLeaf 121 8 := (decodeReplayLeaf 16 1912833349129388150344329791594260988174966792535865372616571923152278639815211423102825550437718813889586173199347331741438677768730716924030994614228340456078695867333986748015054618059249563514647921234599191591194956439186210713818250031198341 (-542697422020479021147/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_5_18 : ReplayLeaf 121 8 := (decodeReplayLeaf 16 554435320650096335111437398894457392586705809590227949185954741731964448482031047031443442526408383002833477600919332482088074275292263633391481724245192959884318180379211001768786951901628463554276535656134280536061997884159701746621374767992965 (-2194292898045121510719/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_5_19 : ReplayLeaf 121 8 := (decodeReplayLeaf 16 1103430712916295182948717271369051527044284426963917289927087437180973072641623509803798599574329110606915238994739164275899627336670404604133759521449458157525948779308586738304067240977916484360510710244887175427318076585192918486461875234148608 (-1103334689912023181469/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_5_20 : ReplayLeaf 121 8 := (decodeReplayLeaf 16 2262435053715318104473987119694831589429719611175881751245087458820328232525010284751985234345692184242042449627648188474810695441916458735132201482050203103174732236134255708550546541776659181986043309763999239464715045280844119496313984868593794 (-106636522791278043/25000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_5_21 : ReplayLeaf 121 8 := (decodeReplayLeaf 16 2565284652325325891236884695836187677042135940214972834124774831336316323982138590643772439843688304854450276321939095290944427076905690961777647352965677334412932346299503446764082461178056409838379185265632974171465170398450320284310374885515392 (-43693031603689437/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_5_22 : ReplayLeaf 121 8 := (decodeReplayLeaf 16 793745956714751688250612657402470790428423303884549370721240813850716263789771568270227309296904041599079105302445211030551308066280659587783963280446257709238045025947841893175353902817184515568257293025377678097609109913761700899843142677381376 (-109104680879824194063/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_5_23 : ReplayLeaf 121 8 := (decodeReplayLeaf 16 1755046248225092750929060364426739879507815870686194541924619434850776111757123632692086538225991770678248029747054823201258081210357685379958250385467167108657215035537648308988091671021380553714825194966265740780084285131578606494596425259118848 (-10925109539913051/2500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_5_24 : ReplayLeaf 121 8 := (decodeReplayLeaf 16 1776034891576769016683483897919522278623188925689464959114884784986397968447309592443165456784072068394486916027054225228334752063879128559782335293545621477744334032068050968066724623545609296993670762461432399964808466741959326708843462555422849 (-1102905866964877123653/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_5_25 : ReplayLeaf 121 8 := (decodeReplayLeaf 16 2701634243109500451229466959088427575639112277794332033865107896395443214282406980602148829710421549720878640908662704643449125673373156654368721599852891398052117489657326505067079411754762900125203862613162329217511834524679772245999708590768387 (-215955286800730593/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_5_26 : ReplayLeaf 121 8 := (decodeReplayLeaf 16 786409369647250071287379010377853541383694856156858400348712329405025492124448591257348513374722831595110093425799519311236298642610501862398149600100451110766582541193543868254378605217001527613590040932987029809255759995853478450325969204437251 (-551018200633046227209/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_5_27 : ReplayLeaf 121 8 := (decodeReplayLeaf 16 2685711519535479644938968652617124659874561813647410033219056758166173920772583018198426916340033017362425740180824975072740183360369193925326727497402400077255916686639352608099945776862484935467230466978999272316080685257086206749618272879444229 (-108794912788642227/25000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_5_28 : ReplayLeaf 121 8 := (decodeReplayLeaf 16 557374013589005753031044661655883332282695696390470729371613989823872782013421362379851352182784547258052926538972655608262803367057463133715441864117529395461004086979475711458985347930285133206426816373793808122198900175826666034758502747750530 (-1100323711894619304693/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p22_5 : ChartTree 121 8 :=
  .split 1 true
    (.split 2 false
      (.split 0 false
        (.split 1 false
          (.split 0 true
            (.leaf leaf_Hlawka330_advB2Span2Cap64p22_5_0)
            (.leaf leaf_Hlawka330_advB2Span2Cap64p22_5_1))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p22_5_2))
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p22_5_3)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p22_5_4)))
      (.split 2 true
        (.split 1 false
          (.split 0 false
            (.split 0 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p22_5_5)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p22_5_6))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p22_5_7))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p22_5_8))
        (.split 1 false
          (.split 0 true
            (.split 0 false
              (.leaf leaf_Hlawka330_advB2Span2Cap64p22_5_9)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p22_5_10))
            (.split 0 false
              (.leaf leaf_Hlawka330_advB2Span2Cap64p22_5_11)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p22_5_12)))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p22_5_13))))
    (.split 2 false
      (.split 1 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p22_5_14)
        (.split 2 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p22_5_15)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p22_5_16)))
      (.split 1 false
        (.split 2 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p22_5_17)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p22_5_18))
        (.split 2 true
          (.split 0 false
            (.split 0 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p22_5_19)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p22_5_20))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p22_5_21))
          (.split 0 false
            (.split 0 true
              (.split 1 false
                (.leaf leaf_Hlawka330_advB2Span2Cap64p22_5_22)
                (.leaf leaf_Hlawka330_advB2Span2Cap64p22_5_23))
              (.leaf leaf_Hlawka330_advB2Span2Cap64p22_5_24))
            (.split 0 true
              (.split 2 false
                (.leaf leaf_Hlawka330_advB2Span2Cap64p22_5_25)
                (.leaf leaf_Hlawka330_advB2Span2Cap64p22_5_26))
              (.split 2 false
                (.leaf leaf_Hlawka330_advB2Span2Cap64p22_5_27)
                (.leaf leaf_Hlawka330_advB2Span2Cap64p22_5_28)))))))

private theorem support_Hlawka330_advB2Span2Cap64p22_5 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p22_5.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p22_5_0_valid : leaf_Hlawka330_advB2Span2Cap64p22_5_0.Valid model_Hlawka330_advB2Span2Cap64p22_5 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_5) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p22_5_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_5_1_valid : leaf_Hlawka330_advB2Span2Cap64p22_5_1.Valid model_Hlawka330_advB2Span2Cap64p22_5 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_5) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p22_5_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_5_2_valid : leaf_Hlawka330_advB2Span2Cap64p22_5_2.Valid model_Hlawka330_advB2Span2Cap64p22_5 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p22_5_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_5_3_valid : leaf_Hlawka330_advB2Span2Cap64p22_5_3.Valid model_Hlawka330_advB2Span2Cap64p22_5 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p22_5_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_5_4_valid : leaf_Hlawka330_advB2Span2Cap64p22_5_4.Valid model_Hlawka330_advB2Span2Cap64p22_5 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p22_5_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_5_5_valid : leaf_Hlawka330_advB2Span2Cap64p22_5_5.Valid model_Hlawka330_advB2Span2Cap64p22_5 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_5) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p22_5_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_5_6_valid : leaf_Hlawka330_advB2Span2Cap64p22_5_6.Valid model_Hlawka330_advB2Span2Cap64p22_5 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_5) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p22_5_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_5_7_valid : leaf_Hlawka330_advB2Span2Cap64p22_5_7.Valid model_Hlawka330_advB2Span2Cap64p22_5 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_5) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p22_5_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_5_8_valid : leaf_Hlawka330_advB2Span2Cap64p22_5_8.Valid model_Hlawka330_advB2Span2Cap64p22_5 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p22_5_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_5_9_valid : leaf_Hlawka330_advB2Span2Cap64p22_5_9.Valid model_Hlawka330_advB2Span2Cap64p22_5 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_5) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p22_5_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_5_10_valid : leaf_Hlawka330_advB2Span2Cap64p22_5_10.Valid model_Hlawka330_advB2Span2Cap64p22_5 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_5) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p22_5_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_5_11_valid : leaf_Hlawka330_advB2Span2Cap64p22_5_11.Valid model_Hlawka330_advB2Span2Cap64p22_5 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_5) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 true true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p22_5_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_5_12_valid : leaf_Hlawka330_advB2Span2Cap64p22_5_12.Valid model_Hlawka330_advB2Span2Cap64p22_5 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_5) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 true true).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p22_5_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_5_13_valid : leaf_Hlawka330_advB2Span2Cap64p22_5_13.Valid model_Hlawka330_advB2Span2Cap64p22_5 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p22_5_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_5_14_valid : leaf_Hlawka330_advB2Span2Cap64p22_5_14.Valid model_Hlawka330_advB2Span2Cap64p22_5 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p22_5_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_5_15_valid : leaf_Hlawka330_advB2Span2Cap64p22_5_15.Valid model_Hlawka330_advB2Span2Cap64p22_5 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false true).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p22_5_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_5_16_valid : leaf_Hlawka330_advB2Span2Cap64p22_5_16.Valid model_Hlawka330_advB2Span2Cap64p22_5 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p22_5_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_5_17_valid : leaf_Hlawka330_advB2Span2Cap64p22_5_17.Valid model_Hlawka330_advB2Span2Cap64p22_5 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false false).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p22_5_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_5_18_valid : leaf_Hlawka330_advB2Span2Cap64p22_5_18.Valid model_Hlawka330_advB2Span2Cap64p22_5 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p22_5_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_5_19_valid : leaf_Hlawka330_advB2Span2Cap64p22_5_19.Valid model_Hlawka330_advB2Span2Cap64p22_5 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_5) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p22_5_19 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_5_20_valid : leaf_Hlawka330_advB2Span2Cap64p22_5_20.Valid model_Hlawka330_advB2Span2Cap64p22_5 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_5) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p22_5_20 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_5_21_valid : leaf_Hlawka330_advB2Span2Cap64p22_5_21.Valid model_Hlawka330_advB2Span2Cap64p22_5 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_5) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p22_5_21 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_5_22_valid : leaf_Hlawka330_advB2Span2Cap64p22_5_22.Valid model_Hlawka330_advB2Span2Cap64p22_5 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_5) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false false).bisect 0 true false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p22_5_22 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_5_23_valid : leaf_Hlawka330_advB2Span2Cap64p22_5_23.Valid model_Hlawka330_advB2Span2Cap64p22_5 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_5) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false false).bisect 0 true false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p22_5_23 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_5_24_valid : leaf_Hlawka330_advB2Span2Cap64p22_5_24.Valid model_Hlawka330_advB2Span2Cap64p22_5 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_5) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p22_5_24 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_5_25_valid : leaf_Hlawka330_advB2Span2Cap64p22_5_25.Valid model_Hlawka330_advB2Span2Cap64p22_5 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_5) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p22_5_25 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_5_26_valid : leaf_Hlawka330_advB2Span2Cap64p22_5_26.Valid model_Hlawka330_advB2Span2Cap64p22_5 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_5) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p22_5_26 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_5_27_valid : leaf_Hlawka330_advB2Span2Cap64p22_5_27.Valid model_Hlawka330_advB2Span2Cap64p22_5 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_5) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p22_5_27 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_5_28_valid : leaf_Hlawka330_advB2Span2Cap64p22_5_28.Valid model_Hlawka330_advB2Span2Cap64p22_5 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_5) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p22_5_28 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p22_5 : tree_Hlawka330_advB2Span2Cap64p22_5.Valid model_Hlawka330_advB2Span2Cap64p22_5 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p22_5_0_valid,leaf_Hlawka330_advB2Span2Cap64p22_5_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p22_5_2_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p22_5_3_valid,leaf_Hlawka330_advB2Span2Cap64p22_5_4_valid⟩⟩,⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p22_5_5_valid,leaf_Hlawka330_advB2Span2Cap64p22_5_6_valid⟩,leaf_Hlawka330_advB2Span2Cap64p22_5_7_valid⟩,leaf_Hlawka330_advB2Span2Cap64p22_5_8_valid⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p22_5_9_valid,leaf_Hlawka330_advB2Span2Cap64p22_5_10_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p22_5_11_valid,leaf_Hlawka330_advB2Span2Cap64p22_5_12_valid⟩⟩,leaf_Hlawka330_advB2Span2Cap64p22_5_13_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p22_5_14_valid,⟨leaf_Hlawka330_advB2Span2Cap64p22_5_15_valid,leaf_Hlawka330_advB2Span2Cap64p22_5_16_valid⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p22_5_17_valid,leaf_Hlawka330_advB2Span2Cap64p22_5_18_valid⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p22_5_19_valid,leaf_Hlawka330_advB2Span2Cap64p22_5_20_valid⟩,leaf_Hlawka330_advB2Span2Cap64p22_5_21_valid⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p22_5_22_valid,leaf_Hlawka330_advB2Span2Cap64p22_5_23_valid⟩,leaf_Hlawka330_advB2Span2Cap64p22_5_24_valid⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p22_5_25_valid,leaf_Hlawka330_advB2Span2Cap64p22_5_26_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p22_5_27_valid,leaf_Hlawka330_advB2Span2Cap64p22_5_28_valid⟩⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p22_5 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p22_5.orders model_Hlawka330_advB2Span2Cap64p22_5.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p22_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p22_5.orders model_Hlawka330_advB2Span2Cap64p22_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p22_5.orders model_Hlawka330_advB2Span2Cap64p22_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p22_5.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p22_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p22_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p22_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p22_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p22_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p22_0_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p22_5_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p22_5_7_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p22_5.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p22_5.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p22_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p22_5.signs i (model_Hlawka330_advB2Span2Cap64p22_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p22_5 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p22_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p22_5 valid_Hlawka330_advB2Span2Cap64p22_5
private def cap_Hlawka330_advB2Span2Cap64p22_6_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p22_6_5_valid : cap_Hlawka330_advB2Span2Cap64p22_6_5.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p22_6_5) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p22_6_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(863841/4000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p22_6_6_valid : cap_Hlawka330_advB2Span2Cap64p22_6_6.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p22_6_6) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p22_6 : ChartReplay 128 19 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 176500295378885013637263245066438008431293943660183322854257275982866304158640626389865449557976367955468614123923333068002746604747428121223427793844743430491047422320451639214246006365381445649264285946070878982633065337927424546704506387126178075736720662419485400346629588091291393474403302842081133213218538342700551526608174687454379578719652599906383885013914464389249120817173159547165943732274387544103761545925994126578208324517044225864169847879980780263619633703128339930165997693 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p22_0_1,cap_Hlawka330_advB2Span2Cap64p22_0_0,cap_Hlawka330_advB2Span2Cap64p22_3_1,cap_Hlawka330_advB2Span2Cap64p22_0_4,cap_Hlawka330_advB2Span2Cap64p22_0_3,cap_Hlawka330_advB2Span2Cap64p22_6_5,cap_Hlawka330_advB2Span2Cap64p22_6_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p22_6_0 : ReplayLeaf 19 7 := (decodeReplayLeaf 16 826167874548061749704558462873517364027409625964125624587065744504077441522822511919614322521610982216683751652864364205309432053938764973212043410393877200563995920233249277763574269630673267599712017734625860108497218005602025708513003515400448 (-5488853922518865351/1250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_6_1 : ReplayLeaf 19 7 := (decodeReplayLeaf 16 2985917224375919792698531331323869404878878421168703564026705388011977731207921545549901472944036102156137345243395326510732777488037689873928015278111821844341162510067950567185320093746027211389934724094071776173619307689966466893743461523808512 (-106079639059506164733/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_6_2 : ReplayLeaf 19 7 := (decodeReplayLeaf 16 3331529268388751026984405758538322209665050951000422466742825357043185935703589025677372935328915895732659038452194957713583663246273177155377637296018494124633611024258166960099080777667478373169285747268671615620811470074026131309786584354537600 (-10806435908799030873/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_6_3 : ReplayLeaf 19 7 := (decodeReplayLeaf 16 1153034176470213730650664730529311380430702133026245618929319118721442906371991623880257464056682770178460691661665912311357998533344973611557201819440660811343528697384785284739789408959312029219548788315186312623505502247711567637794064360309254 (-55161238786695485019/12500000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p22_6 : ChartTree 19 7 :=
  .split 1 true
    (.split 0 false
      (.split 1 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p22_6_0)
        (.leaf leaf_Hlawka330_advB2Span2Cap64p22_6_1))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p22_6_2))
    (.leaf leaf_Hlawka330_advB2Span2Cap64p22_6_3)

private theorem support_Hlawka330_advB2Span2Cap64p22_6 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p22_6.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p22_6_0_valid : leaf_Hlawka330_advB2Span2Cap64p22_6_0.Valid model_Hlawka330_advB2Span2Cap64p22_6 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_6) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p22_6_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_6_1_valid : leaf_Hlawka330_advB2Span2Cap64p22_6_1.Valid model_Hlawka330_advB2Span2Cap64p22_6 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_6) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p22_6_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_6_2_valid : leaf_Hlawka330_advB2Span2Cap64p22_6_2.Valid model_Hlawka330_advB2Span2Cap64p22_6 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_6) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p22_6_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_6_3_valid : leaf_Hlawka330_advB2Span2Cap64p22_6_3.Valid model_Hlawka330_advB2Span2Cap64p22_6 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_6) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p22_6_3 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p22_6 : tree_Hlawka330_advB2Span2Cap64p22_6.Valid model_Hlawka330_advB2Span2Cap64p22_6 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p22_6_0_valid,leaf_Hlawka330_advB2Span2Cap64p22_6_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p22_6_2_valid⟩,leaf_Hlawka330_advB2Span2Cap64p22_6_3_valid⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p22_6 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p22_6.orders model_Hlawka330_advB2Span2Cap64p22_6.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p22_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p22_6.orders model_Hlawka330_advB2Span2Cap64p22_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p22_6.orders model_Hlawka330_advB2Span2Cap64p22_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p22_6.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p22_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p22_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p22_3_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p22_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p22_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p22_6_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p22_6_6_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p22_6.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p22_6.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p22_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p22_6.signs i (model_Hlawka330_advB2Span2Cap64p22_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p22_6 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p22_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p22_6 valid_Hlawka330_advB2Span2Cap64p22_6
private def model_Hlawka330_advB2Span2Cap64p22_7 : ChartReplay 128 23 3 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,true,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 14558918791219440310434997227038405356021275408006685544846726789195791694564228579588141940049330020477016939355591360633134180464153285414892340241392811289688507718585586863828815475413941446966552042677544618613624670293869824988792748353872241731173935486841236273473861904813386999219327403106896912183439248211170734542805762607294610499813791098504678363590652126470867560367330877914761167107300740659735068500099472348780161147532565610296255743842163957722344665083318146761750266358914644148298162318502681882670717811867301677048199198948827969717003191785426787491903868453201365732 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p22_0_1,cap_Hlawka330_advB2Span2Cap64p22_0_4,cap_Hlawka330_advB2Span2Cap64p22_0_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p22_7_0 : ReplayLeaf 23 3 := (decodeReplayLeaf 16 474594104693607036174182657083082262975647447037578922647919436969110966904953526294113730814151540301232402236141946893297278177152082882453957176516806027548313999759837380466041920147311016729410586017856842957256798954387516056461238532456577 (-10831617443552213937/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_7_1 : ReplayLeaf 23 3 := (decodeReplayLeaf 16 1500873545679077983468553145563189409657920876565241578394812432729660311799731084712018951293258389354698890680875780790543156420685751518772363378204623289859533639712472000427181408982335881001731040916914693264992147781101087012240562901389441 (-216769437833908291929/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_7_2 : ReplayLeaf 23 3 := (decodeReplayLeaf 16 825634772003538327118220742138312671631625124798175010957302799121638275453953508520519678423431765841155657814043112615535301293110530432329858170570546004917843754809561212770508910297059922844403236758226485180462946251884870675133293703778433 (-216544739893226918799/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_7_3 : ReplayLeaf 23 3 := (decodeReplayLeaf 16 1426909324896437107556924025406730186924331653910384825225253630808132119384965960265052343085384683555351363894562348474124986889259961100627449834286391396183363766146209963460693255640642774914128209609054087009097075095456892173552907225334273 (-2121348429302596147149/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p22_7_4 : ReplayLeaf 23 3 := (decodeReplayLeaf 13 154644853011642161385136852697368408079530153350362697026571036137868697613945233923867569441812902385737565648742064582233154475619972331780843294875217635268281222920934209875272024341897769964034 (-135438030327446390283/31250000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p22_7 : ChartTree 23 3 :=
  .split 2 false
    (.leaf leaf_Hlawka330_advB2Span2Cap64p22_7_0)
    (.split 2 true
      (.leaf leaf_Hlawka330_advB2Span2Cap64p22_7_1)
      (.split 1 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p22_7_2)
        (.split 1 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p22_7_3)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p22_7_4))))

private theorem support_Hlawka330_advB2Span2Cap64p22_7 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p22_7.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p22_7_0_valid : leaf_Hlawka330_advB2Span2Cap64p22_7_0.Valid model_Hlawka330_advB2Span2Cap64p22_7 ((tailRatioRanges (1:ℚ)).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_7) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p22_7_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_7_1_valid : leaf_Hlawka330_advB2Span2Cap64p22_7_1.Valid model_Hlawka330_advB2Span2Cap64p22_7 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_7) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p22_7_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_7_2_valid : leaf_Hlawka330_advB2Span2Cap64p22_7_2.Valid model_Hlawka330_advB2Span2Cap64p22_7 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_7) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p22_7_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_7_3_valid : leaf_Hlawka330_advB2Span2Cap64p22_7_3.Valid model_Hlawka330_advB2Span2Cap64p22_7 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p22_7_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p22_7_4_valid : leaf_Hlawka330_advB2Span2Cap64p22_7_4.Valid model_Hlawka330_advB2Span2Cap64p22_7 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p22_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p22_7_4 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p22_7 : tree_Hlawka330_advB2Span2Cap64p22_7.Valid model_Hlawka330_advB2Span2Cap64p22_7 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_Hlawka330_advB2Span2Cap64p22_7_0_valid,⟨leaf_Hlawka330_advB2Span2Cap64p22_7_1_valid,⟨leaf_Hlawka330_advB2Span2Cap64p22_7_2_valid,⟨leaf_Hlawka330_advB2Span2Cap64p22_7_3_valid,leaf_Hlawka330_advB2Span2Cap64p22_7_4_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p22_7 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,true,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p22_7.orders model_Hlawka330_advB2Span2Cap64p22_7.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p22_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p22_7.orders model_Hlawka330_advB2Span2Cap64p22_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p22_7.orders model_Hlawka330_advB2Span2Cap64p22_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p22_7.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p22_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p22_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p22_0_5_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p22_7.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p22_7.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p22_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p22_7.signs i (model_Hlawka330_advB2Span2Cap64p22_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p22_7 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p22_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p22_7 valid_Hlawka330_advB2Span2Cap64p22_7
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
    let O : Fin 8 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![0,1,2]]]
    let S : Fin 8 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,false,false]],![![true,true,true],![true,false,false],![false,true,false]],![![true,true,true],![true,false,false],![false,false,false]],![![true,true,true],![true,false,false],![true,true,false]],![![true,true,true],![true,false,false],![false,true,false]],![![true,true,true],![true,false,false],![true,false,false]],![![true,true,true],![true,false,false],![false,false,false]],![![true,true,true],![false,true,true],![false,true,true]]]
    OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p22_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p22_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p22_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p22_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p22_4 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p22_5 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p22_6 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p22_7 p ha hb X h

#print axioms solution
