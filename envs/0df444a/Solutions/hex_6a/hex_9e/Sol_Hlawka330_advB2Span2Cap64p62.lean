-- Prove2me | solution 1 for Hlawka330.advB2Span2Cap64p62
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:25:15.230887+00:00
-- url     : https://prove2.me/submissions/1309ef92-fb39-4f55-912c-39a83638f7b4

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
private def cap_Hlawka330_advB2Span2Cap64p62_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5395607/100000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p62_0_0_valid : cap_Hlawka330_advB2Span2Cap64p62_0_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p62_0_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p62_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p62_0_1_valid : cap_Hlawka330_advB2Span2Cap64p62_0_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p62_0_1) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p62_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5395607/100000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p62_0_2_valid : cap_Hlawka330_advB2Span2Cap64p62_0_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p62_0_2) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p62_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(1268841/25000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p62_0_3_valid : cap_Hlawka330_advB2Span2Cap64p62_0_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p62_0_3) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p62_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(19915681/50000000:ℚ),(863841/4000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p62_0_4_valid : cap_Hlawka330_advB2Span2Cap64p62_0_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p62_0_4) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p62_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3355939925491/5000000000000:ℚ),(38116687/100000000:ℚ),(38116687/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p62_0_5_valid : cap_Hlawka330_advB2Span2Cap64p62_0_5.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p62_0_5) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p62_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(19915681/50000000:ℚ),(1268841/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p62_0_6_valid : cap_Hlawka330_advB2Span2Cap64p62_0_6.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p62_0_6) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p62_0 : ChartReplay 128 37 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 3951712287433162381145155641136034639388194535155479704295270905112432975844702804126189316965597520432316788377778509443778921892260808448993882958692378814480728035048985641636440733865239522303008836029994569829276509344073379728054271703202821234280949041365094451381522761274817407287731308983207290229740044568671884311435879244772223153579515444212283003367094354311507212671428176403011586555900421029982263671700440300438699140966952892228887561921685554532917415775480923455026523062219369028023275396083445271269652493413784121579622283003720104056689562123983272379181926421944957776853927592296490711980836635455974490484139450833683836703943781348057859144444516637448236534786826328722563494020850119451845048351878838531690329400031678344711383782349304669172469417533299723622675143509161726648206257482628689496810257897256244079472592046985535363447269783288370145970624790743881500318230387698634405041325772552955519837245730905173585276 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p62_0_0,cap_Hlawka330_advB2Span2Cap64p62_0_1,cap_Hlawka330_advB2Span2Cap64p62_0_2,cap_Hlawka330_advB2Span2Cap64p62_0_3,cap_Hlawka330_advB2Span2Cap64p62_0_4,cap_Hlawka330_advB2Span2Cap64p62_0_5,cap_Hlawka330_advB2Span2Cap64p62_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p62_0_0 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 3829541959990679760884715153159292085209296383446208308673800428714715820245600948350258217098432744122876631383691687147097623249594991429644944994374420146522882280023553410830479436447379707115407602136273006925426132967721224375575752167850240 (-220537040032781937/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p62_0_1 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 3711083094727754943263369220509066769526451299593682235608014526125889314442864695763773498080725672315157975301363306208278596271835526451730732236817401842188048466247201426642780149538539542667542610900499814842865476182779775457527747654520961 (-42743037390852459/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p62_0_2 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 3830807476198632654862735565887277854921927926883178111124022684183991702754097206766954974132178727560654054151611157783936275282097682129442530030656765435417002333003756927945432919145081098948896622349098615308227402588998842954837277223076100 (-55152478968724553691/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p62_0_3 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 3745618382432317454510277730193349661138104273706232974846375246989012313788199974672429780339719042616497007024679769617834865021176317938327408061289933559047466873735186522656573302657420284542656904635651713404679491799637307104347595876606085 (-5392600354482789/1250000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p62_0_4 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 3687377079213092778995455198689328001233304279799150344919412780207249781846458034797532004491543417481184564471325689671231609623593131416463350238220305874630267947499214913025261644784846319996426119341370401094849307414413615270172532797596165 (-548752371745768746723/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p62_0_5 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 2973097914534846399798675513962511351895635998400822468512800326078956973596483828927329714872339841194032521599095456888141441325738499870154263982822693300450166349532140779306635729276980831670915325466842425419300563881533660758678203836993674 (-215029189266433299/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p62_0_6 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 3693302834242481549072031129191581139659271006117754129107377293368975657500251608829834745138014494018004008731004295887293285490319011056029903899296155113787994070899445638509025589771135657495239534616576081441455059156016182921775010634420357 (-53172812577294952773/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p62_0_7 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 3510780681705555693997587365547477334125834973135664969909108501992701090532665620168153588134972237840534987211907027129816549305143033135050405957844188093013798892109223229901863730302444454609398360176074916511187624071809335231074480385302663 (-1039851555624398250639/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p62_0_8 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 3042808983986564234895986244220616197810916783911887167734128770516018290009485093031284681435490200121487071130975654903507867679351879010949043330154619241562442250147405622210934999604654693814996866977810126254037276756071208954155316210983048 (-2150659017633815939163/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p62_0_9 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 2912155805000991165225518383863833886269756225840287868559225197531400335812568192880310106219149298729651135667794728147969046070061157019426236692855757473743801789183554231780077458237819307937655928413913189007696541249923154327118204627399173 (-2151351195114878529189/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p62_0 : ChartTree 37 7 :=
  .split 2 false
    (.split 1 true
      (.split 0 false
        (.split 0 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p62_0_0)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p62_0_1))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p62_0_2))
      (.split 1 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p62_0_3)
        (.split 2 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p62_0_4)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p62_0_5))))
    (.split 1 false
      (.leaf leaf_Hlawka330_advB2Span2Cap64p62_0_6)
      (.split 1 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p62_0_7)
        (.split 2 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p62_0_8)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p62_0_9))))

private theorem support_Hlawka330_advB2Span2Cap64p62_0 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p62_0.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p62_0_0_valid : leaf_Hlawka330_advB2Span2Cap64p62_0_0.Valid model_Hlawka330_advB2Span2Cap64p62_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p62_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p62_0_1_valid : leaf_Hlawka330_advB2Span2Cap64p62_0_1.Valid model_Hlawka330_advB2Span2Cap64p62_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p62_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p62_0_2_valid : leaf_Hlawka330_advB2Span2Cap64p62_0_2.Valid model_Hlawka330_advB2Span2Cap64p62_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p62_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p62_0_3_valid : leaf_Hlawka330_advB2Span2Cap64p62_0_3.Valid model_Hlawka330_advB2Span2Cap64p62_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p62_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p62_0_4_valid : leaf_Hlawka330_advB2Span2Cap64p62_0_4.Valid model_Hlawka330_advB2Span2Cap64p62_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false true).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p62_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p62_0_5_valid : leaf_Hlawka330_advB2Span2Cap64p62_0_5.Valid model_Hlawka330_advB2Span2Cap64p62_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p62_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p62_0_6_valid : leaf_Hlawka330_advB2Span2Cap64p62_0_6.Valid model_Hlawka330_advB2Span2Cap64p62_0 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p62_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p62_0_7_valid : leaf_Hlawka330_advB2Span2Cap64p62_0_7.Valid model_Hlawka330_advB2Span2Cap64p62_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p62_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p62_0_8_valid : leaf_Hlawka330_advB2Span2Cap64p62_0_8.Valid model_Hlawka330_advB2Span2Cap64p62_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p62_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p62_0_9_valid : leaf_Hlawka330_advB2Span2Cap64p62_0_9.Valid model_Hlawka330_advB2Span2Cap64p62_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p62_0_9 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p62_0 : tree_Hlawka330_advB2Span2Cap64p62_0.Valid model_Hlawka330_advB2Span2Cap64p62_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p62_0_0_valid,leaf_Hlawka330_advB2Span2Cap64p62_0_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p62_0_2_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p62_0_3_valid,⟨leaf_Hlawka330_advB2Span2Cap64p62_0_4_valid,leaf_Hlawka330_advB2Span2Cap64p62_0_5_valid⟩⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p62_0_6_valid,⟨leaf_Hlawka330_advB2Span2Cap64p62_0_7_valid,⟨leaf_Hlawka330_advB2Span2Cap64p62_0_8_valid,leaf_Hlawka330_advB2Span2Cap64p62_0_9_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p62_0 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p62_0.orders model_Hlawka330_advB2Span2Cap64p62_0.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p62_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p62_0.orders model_Hlawka330_advB2Span2Cap64p62_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p62_0.orders model_Hlawka330_advB2Span2Cap64p62_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p62_0.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p62_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p62_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p62_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p62_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p62_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p62_0_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p62_0_6_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p62_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p62_0.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p62_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p62_0.signs i (model_Hlawka330_advB2Span2Cap64p62_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p62_0 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p62_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p62_0 valid_Hlawka330_advB2Span2Cap64p62_0
private def cap_Hlawka330_advB2Span2Cap64p62_1_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p62_1_1_valid : cap_Hlawka330_advB2Span2Cap64p62_1_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p62_1_1) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p62_1_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(863841/4000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p62_1_3_valid : cap_Hlawka330_advB2Span2Cap64p62_1_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p62_1_3) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p62_1 : ChartReplay 128 17 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 22637752448622467086202319735315137258147618532082098847061506888347102513141232289507475585418396998257197331092873736935050192407085029666884355605909434641734536598726812959717435719738293809734745765300896873280647736217864118194018502902290182075351675965015706717415380385934762110030238496145524462521479164727829029124680725095963806926235462059778368953891898505262496567449613400413542632343639065591375881243939685184596366016844 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p62_0_0,cap_Hlawka330_advB2Span2Cap64p62_1_1,cap_Hlawka330_advB2Span2Cap64p62_0_6,cap_Hlawka330_advB2Span2Cap64p62_1_3]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p62_1_0 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 3829137867897274716497153684653084946317625287448055340186264367219399736649068698377946739885791568577200803767896313715319585857815385121378818949745345431686518045508524724968364280223333150663647091496452544419598603311706330367076426224091270 (-22051376550448983/5000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p62_1_1 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 3200943368626928384888002635088168218972589181091878809661500472696855524700550656937280081469634339124583909627646383012345863491600577547262304726318832620367068904632078577236248054211876186165928211440126664473157269537064615607146237663445249 (-219427639775631572559/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p62_1_2 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 3630242536155069717078803273071614960367339213499969325075122115423364559421347080034224277784123820593008025567794472641923511863857515589046053762519567833636533672389913569805984483837545253346396061439520787693714230611581607266355044408815873 (-2090597151679793154189/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p62_1 : ChartTree 17 4 :=
  .split 2 true
    (.split 2 false
      (.leaf leaf_Hlawka330_advB2Span2Cap64p62_1_0)
      (.leaf leaf_Hlawka330_advB2Span2Cap64p62_1_1))
    (.leaf leaf_Hlawka330_advB2Span2Cap64p62_1_2)

private theorem support_Hlawka330_advB2Span2Cap64p62_1 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p62_1.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p62_1_0_valid : leaf_Hlawka330_advB2Span2Cap64p62_1_0.Valid model_Hlawka330_advB2Span2Cap64p62_1 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p62_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p62_1_1_valid : leaf_Hlawka330_advB2Span2Cap64p62_1_1.Valid model_Hlawka330_advB2Span2Cap64p62_1 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p62_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p62_1_2_valid : leaf_Hlawka330_advB2Span2Cap64p62_1_2.Valid model_Hlawka330_advB2Span2Cap64p62_1 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_1) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p62_1_2 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p62_1 : tree_Hlawka330_advB2Span2Cap64p62_1.Valid model_Hlawka330_advB2Span2Cap64p62_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_Hlawka330_advB2Span2Cap64p62_1_0_valid,leaf_Hlawka330_advB2Span2Cap64p62_1_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p62_1_2_valid⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p62_1 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p62_1.orders model_Hlawka330_advB2Span2Cap64p62_1.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p62_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p62_1.orders model_Hlawka330_advB2Span2Cap64p62_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p62_1.orders model_Hlawka330_advB2Span2Cap64p62_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p62_1.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p62_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p62_1_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p62_0_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p62_1_3_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p62_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p62_1.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p62_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p62_1.signs i (model_Hlawka330_advB2Span2Cap64p62_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p62_1 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p62_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p62_1 valid_Hlawka330_advB2Span2Cap64p62_1
private def model_Hlawka330_advB2Span2Cap64p62_2 : ChartReplay 128 27 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 605592636940167792649416287116150994734786516597429623536256374062556517971675458481449676844312248729980231783702690625658875640553301753665014047318806576305560919100527580767852159438645040643104784390720060499121797362221947298543242102927417087390083340947795144067808942121277496924247157622617177601839364654577393325356365880990577903248964342885148337899285346232420455457465026774619491023731079357617328872729097825661737916580929255708405005133534436545717169500905170450695604564759028614969993233422180625910644869574144035463935512363037032291236635567568350749250438047993844946016978544794682756777379024960711507694514269761512890072634878227207503252478585739895443071514566697039 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p62_0_0,cap_Hlawka330_advB2Span2Cap64p62_0_6,cap_Hlawka330_advB2Span2Cap64p62_0_1,cap_Hlawka330_advB2Span2Cap64p62_1_3,cap_Hlawka330_advB2Span2Cap64p62_1_1]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p62_2_0 : ReplayLeaf 27 5 := (decodeReplayLeaf 16 3833420738776900353110285847898720742074735515740780051314937001576757253373354454970299056580145103231098437239756873207876334323252667662398151460519165470550205854940187211104916218883518816952004596608472140234620178808320735435828094210998402 (-44152082460020931/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p62_2_1 : ReplayLeaf 27 5 := (decodeReplayLeaf 16 3412415383044418236102156706410737725439181614540039930718126699852915114010623229578349820823861602067843728851067807376407575836458357991453476532949661134586130966600855171534416326017790657273760396464475671825246215311526919423690239953653888 (-98257700206990431/25000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p62_2_2 : ReplayLeaf 27 5 := (decodeReplayLeaf 16 3417006753779289758478825454203540047635684621295562322700949084790829493788597288088273467670721208714435691008210272574486309919628221142974625712642685163645115555024432371515498589452969098127491751448796438520167982610190313610468991929888896 (-768671139374559/195312500000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p62_2_3 : ReplayLeaf 27 5 := (decodeReplayLeaf 16 3243607538957661101223553059522238823795968294063528561570659456505877786929460170958533347051455777953550149466805715813705689720610268803357679560690504864089481318855314106830166464410381006300276658500930511095611148741670757129961654845964418 (-186794039688809973/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p62_2_4 : ReplayLeaf 27 5 := (decodeReplayLeaf 16 3226003980854858070783711072115551602026329233960063448184244951430700890082369771765600123617775709221856383433474157635310423091660011467879728969096943395951222937872698264675633553398172486678849511220759577205061993508856850166173294044524674 (-185780276482460289/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p62_2_5 : ReplayLeaf 27 5 := (decodeReplayLeaf 16 3733083791598140709983322291176953980440945278200036711989405186170130245732783691265100457940294125328292322056165054220022082760567080755633194536029173517024413309108098713967901702366656782179669878708458776492157337244455584346530331513667714 (-42996434041833687/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p62_2_6 : ReplayLeaf 27 5 := (decodeReplayLeaf 16 3707608434081871638605753308338352687178911510263196382815522335788894723797113839711909035268114385091154344932855278570525975741074006366585779524895373009112681847406392519423497611407655819177741381952609320009595375199551631347827282840518786 (-427030172790301538379/100000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p62_2 : ChartTree 27 5 :=
  .split 2 true
    (.split 2 false
      (.split 1 true
        (.split 0 true
          (.split 0 false
            (.split 1 false
              (.leaf leaf_Hlawka330_advB2Span2Cap64p62_2_0)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p62_2_1))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p62_2_2))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p62_2_3))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p62_2_4))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p62_2_5))
    (.leaf leaf_Hlawka330_advB2Span2Cap64p62_2_6)

private theorem support_Hlawka330_advB2Span2Cap64p62_2 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p62_2.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p62_2_0_valid : leaf_Hlawka330_advB2Span2Cap64p62_2_0.Valid model_Hlawka330_advB2Span2Cap64p62_2 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p62_2_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p62_2_1_valid : leaf_Hlawka330_advB2Span2Cap64p62_2_1.Valid model_Hlawka330_advB2Span2Cap64p62_2 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p62_2_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p62_2_2_valid : leaf_Hlawka330_advB2Span2Cap64p62_2_2.Valid model_Hlawka330_advB2Span2Cap64p62_2 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p62_2_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p62_2_3_valid : leaf_Hlawka330_advB2Span2Cap64p62_2_3.Valid model_Hlawka330_advB2Span2Cap64p62_2 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p62_2_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p62_2_4_valid : leaf_Hlawka330_advB2Span2Cap64p62_2_4.Valid model_Hlawka330_advB2Span2Cap64p62_2 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p62_2_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p62_2_5_valid : leaf_Hlawka330_advB2Span2Cap64p62_2_5.Valid model_Hlawka330_advB2Span2Cap64p62_2 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_2) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p62_2_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p62_2_6_valid : leaf_Hlawka330_advB2Span2Cap64p62_2_6.Valid model_Hlawka330_advB2Span2Cap64p62_2 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_2) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p62_2_6 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p62_2 : tree_Hlawka330_advB2Span2Cap64p62_2.Valid model_Hlawka330_advB2Span2Cap64p62_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p62_2_0_valid,leaf_Hlawka330_advB2Span2Cap64p62_2_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p62_2_2_valid⟩,leaf_Hlawka330_advB2Span2Cap64p62_2_3_valid⟩,leaf_Hlawka330_advB2Span2Cap64p62_2_4_valid⟩,leaf_Hlawka330_advB2Span2Cap64p62_2_5_valid⟩,leaf_Hlawka330_advB2Span2Cap64p62_2_6_valid⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p62_2 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p62_2.orders model_Hlawka330_advB2Span2Cap64p62_2.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p62_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p62_2.orders model_Hlawka330_advB2Span2Cap64p62_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p62_2.orders model_Hlawka330_advB2Span2Cap64p62_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p62_2.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p62_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p62_0_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p62_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p62_1_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p62_1_1_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p62_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p62_2.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p62_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p62_2.signs i (model_Hlawka330_advB2Span2Cap64p62_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p62_2 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p62_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p62_2 valid_Hlawka330_advB2Span2Cap64p62_2
private def model_Hlawka330_advB2Span2Cap64p62_3 : ChartReplay 128 13 3 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 2255370997530416961462362397461073132433467873382756472889076702980365441413831806288929064197440772985789722777509406266952604072384202823825192132253310296838382261156530904701591299270811097643202483120705857160221601861836888370427619585118880978203153396965552100089935098621295573231534012321365951930384963280731697365400304677423 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p62_0_1,cap_Hlawka330_advB2Span2Cap64p62_1_1,cap_Hlawka330_advB2Span2Cap64p62_1_3]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p62_3_0 : ReplayLeaf 13 3 := (decodeReplayLeaf 16 3826663331275529812523596151822444203729389713969978596963431632814895318803218240279574549366886893570734744599107302833124339075719585458365879182921318050977485389022865109255393117210473411934286846973267607771770632643776983673262898207785088 (-5509281544169121/1250000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p62_3_1 : ReplayLeaf 13 3 := (decodeReplayLeaf 16 3184518850919901888599256104802310488585457515425383527254206390596775615872762340179856264942062671815442388514574786075587085176856582517690317549823756438008369411102065771788583307915914659717231213135810419206359678751077720483796539233382530 (-7335648598964841/2000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p62_3 : ChartTree 13 3 :=
  .split 0 true
    (.leaf leaf_Hlawka330_advB2Span2Cap64p62_3_0)
    (.leaf leaf_Hlawka330_advB2Span2Cap64p62_3_1)

private theorem support_Hlawka330_advB2Span2Cap64p62_3 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p62_3.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p62_3_0_valid : leaf_Hlawka330_advB2Span2Cap64p62_3_0.Valid model_Hlawka330_advB2Span2Cap64p62_3 ((tailRatioRanges (1:ℚ)).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_3) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p62_3_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p62_3_1_valid : leaf_Hlawka330_advB2Span2Cap64p62_3_1.Valid model_Hlawka330_advB2Span2Cap64p62_3 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_3) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p62_3_1 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p62_3 : tree_Hlawka330_advB2Span2Cap64p62_3.Valid model_Hlawka330_advB2Span2Cap64p62_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_Hlawka330_advB2Span2Cap64p62_3_0_valid,leaf_Hlawka330_advB2Span2Cap64p62_3_1_valid⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p62_3 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p62_3.orders model_Hlawka330_advB2Span2Cap64p62_3.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p62_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p62_3.orders model_Hlawka330_advB2Span2Cap64p62_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p62_3.orders model_Hlawka330_advB2Span2Cap64p62_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p62_3.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p62_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p62_1_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p62_1_3_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p62_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p62_3.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p62_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p62_3.signs i (model_Hlawka330_advB2Span2Cap64p62_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p62_3 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p62_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p62_3 valid_Hlawka330_advB2Span2Cap64p62_3

private def model_Hlawka330_advB2Span2Cap64p62_4 : ChartReplay 128 5 0 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 1508577814939315532824018055964565737538740205077882693976084672721626168847808285454696600273495057899249552758073214066878762920 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p62_4_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 16 3922737567899551430115261644927227842640189880567554190856332409300949686150387467516037617409769768007011581749270239558495299816150010135509295306787958742575678024248058822272448291377723320970702504326581143261479486293582013763972054635683841 (-220506075089531497/50000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p62_4 : ChartTree 5 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p62_4_0

private theorem support_Hlawka330_advB2Span2Cap64p62_4 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p62_4.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p62_4_0_valid : leaf_Hlawka330_advB2Span2Cap64p62_4_0.Valid model_Hlawka330_advB2Span2Cap64p62_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_4) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p62_4_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p62_4 : tree_Hlawka330_advB2Span2Cap64p62_4.Valid model_Hlawka330_advB2Span2Cap64p62_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p62_4_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p62_4 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p62_4.orders model_Hlawka330_advB2Span2Cap64p62_4.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p62_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p62_4.orders model_Hlawka330_advB2Span2Cap64p62_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p62_4.orders model_Hlawka330_advB2Span2Cap64p62_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p62_4.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p62_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p62_4.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p62_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p62_4.signs i (model_Hlawka330_advB2Span2Cap64p62_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p62_4 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p62_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p62_4 valid_Hlawka330_advB2Span2Cap64p62_4
private def model_Hlawka330_advB2Span2Cap64p62_5 : ChartReplay 128 21 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 2167797963556749365890088022332861271934107527203505770113987360646739492204849191210079668441007988060229762435001224512501964140049006776155313663348876966656257434235933579376223788735205213517886444618095896550315933303867179783496754804828668118864762920610945566762169410070594395746995877327881825219226799734771216545418566458968937187741308908068744199991660450230394232278040490485796802935403563935770537001826154064956973838670569554136422001490782745936070443177300267999006490092485350696697190680459541269961268633353690787899913 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p62_0_2,cap_Hlawka330_advB2Span2Cap64p62_0_4,cap_Hlawka330_advB2Span2Cap64p62_0_6,cap_Hlawka330_advB2Span2Cap64p62_0_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p62_5_0 : ReplayLeaf 21 4 := (decodeReplayLeaf 16 3833256460780695935291054369127092075211446661946334263170439709368389537944647389571170952501772985789597490936000730207604648025050890053311159791288519732319949140644333565101892822355914829701726535457306134510222788155455940669277108366372996 (-220750947703052409/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p62_5_1 : ReplayLeaf 21 4 := (decodeReplayLeaf 16 3808291961729552982246245392382334033976894959218600195363277198974325168293485169591439375842350853278789047933688774567021646615301747905565272130846020769152187284538882142091798506394671612209268250761112025345091279145013946966458906277511424 (-43862656954901001/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p62_5_2 : ReplayLeaf 21 4 := (decodeReplayLeaf 16 3622206380604605702609776049179079739745534123156776005951333009703425456639823824989077116770178904151227787656116267637634074810473903508614328200205180420409039904084546675661273129102823259506010882029904709673470942850109992618836861136953472 (-10429846076282412279/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p62_5_3 : ReplayLeaf 21 4 := (decodeReplayLeaf 16 2868739086728872907338663449800020024660819651576254695319003199870509304045013739685154268749134530515286873360769777343271525054799979244044297191007136254445347595759740617569512137392050034887424326424821521897599168031118854779762635615699203 (-10825267470669159/2500000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p62_5 : ChartTree 21 4 :=
  .split 2 false
    (.leaf leaf_Hlawka330_advB2Span2Cap64p62_5_0)
    (.split 0 false
      (.leaf leaf_Hlawka330_advB2Span2Cap64p62_5_1)
      (.split 0 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p62_5_2)
        (.leaf leaf_Hlawka330_advB2Span2Cap64p62_5_3)))

private theorem support_Hlawka330_advB2Span2Cap64p62_5 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p62_5.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p62_5_0_valid : leaf_Hlawka330_advB2Span2Cap64p62_5_0.Valid model_Hlawka330_advB2Span2Cap64p62_5 ((tailRatioRanges (1:ℚ)).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_5) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p62_5_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p62_5_1_valid : leaf_Hlawka330_advB2Span2Cap64p62_5_1.Valid model_Hlawka330_advB2Span2Cap64p62_5 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_5) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p62_5_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p62_5_2_valid : leaf_Hlawka330_advB2Span2Cap64p62_5_2.Valid model_Hlawka330_advB2Span2Cap64p62_5 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p62_5_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p62_5_3_valid : leaf_Hlawka330_advB2Span2Cap64p62_5_3.Valid model_Hlawka330_advB2Span2Cap64p62_5 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p62_5_3 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p62_5 : tree_Hlawka330_advB2Span2Cap64p62_5.Valid model_Hlawka330_advB2Span2Cap64p62_5 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_Hlawka330_advB2Span2Cap64p62_5_0_valid,⟨leaf_Hlawka330_advB2Span2Cap64p62_5_1_valid,⟨leaf_Hlawka330_advB2Span2Cap64p62_5_2_valid,leaf_Hlawka330_advB2Span2Cap64p62_5_3_valid⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p62_5 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p62_5.orders model_Hlawka330_advB2Span2Cap64p62_5.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p62_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p62_5.orders model_Hlawka330_advB2Span2Cap64p62_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p62_5.orders model_Hlawka330_advB2Span2Cap64p62_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p62_5.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p62_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p62_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p62_0_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p62_0_5_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p62_5.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p62_5.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p62_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p62_5.signs i (model_Hlawka330_advB2Span2Cap64p62_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p62_5 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p62_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p62_5 valid_Hlawka330_advB2Span2Cap64p62_5
private def cap_Hlawka330_advB2Span2Cap64p62_6_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(526231/50000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p62_6_0_valid : cap_Hlawka330_advB2Span2Cap64p62_6_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p62_6_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p62_6_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5395607/100000000:ℚ),(526231/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p62_6_2_valid : cap_Hlawka330_advB2Span2Cap64p62_6_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p62_6_2) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p62_6_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9782842759453/10000000000000:ℚ),(38042/390625:ℚ),(1340793/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p62_6_3_valid : cap_Hlawka330_advB2Span2Cap64p62_6_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p62_6_3) (p:=(17/5:ℚ)) (caps:=![⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p62_6_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9782842759453/10000000000000:ℚ),(1340793/25000000:ℚ),(38042/390625:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p62_6_4_valid : cap_Hlawka330_advB2Span2Cap64p62_6_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p62_6_4) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p62_6 : ChartReplay 128 32 10 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 459610092605020599789791619261121509225078250163013899227031476451830631703293929913126535046420840849328808612407657167569289856065654212556605877209615349975266631608188135273847864894847437543693318323639439893434466827474896789238631686511336904583820482262097059119795471027885273287697261505918176832411941389275317532081621560263681535438528907940697165928339739121293375573306746615522351793891223611975853823426575021102910358539884434988838809159893493132010318710541752286820983730737108510866924826550859441133593919632324752965357871072467885231929731297326385714336650851730842641629739203197335537780727795011241396616706002552008564570507300184496398001484367069895796771511482535758257665537220429612947860103427660046847594705430590813286497436569436712328496687682496430472845351536335779351100061797682860823 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p62_6_0,cap_Hlawka330_advB2Span2Cap64p62_0_0,cap_Hlawka330_advB2Span2Cap64p62_6_2,cap_Hlawka330_advB2Span2Cap64p62_6_3,cap_Hlawka330_advB2Span2Cap64p62_6_4,cap_Hlawka330_advB2Span2Cap64p62_0_6,cap_Hlawka330_advB2Span2Cap64p62_1_3,cap_Hlawka330_advB2Span2Cap64p62_0_3,cap_Hlawka330_advB2Span2Cap64p62_0_4,cap_Hlawka330_advB2Span2Cap64p62_1_1]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p62_6_0 : ReplayLeaf 32 10 := (decodeReplayLeaf 16 3832791653290247856478272750139817796926023449200808357318863083848803639737185998776443265134739324444010144636725401445063649863418798532805123063265078956453350320404609756361718178688312923469627917123885117422216720611110616714022574739620096 (-55181045609656839/12500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p62_6_1 : ReplayLeaf 32 10 := (decodeReplayLeaf 16 3710711483157780113154639343292455249588297060973248923033351520072898494457971521079860679516388237278883193610368415135823428806294351060012181353139195140064682654102206432747025804007977288799613711710816010686205552008530734674795278070198400 (-13355861508071091/3125000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p62_6_2 : ReplayLeaf 32 10 := (decodeReplayLeaf 16 3770744554786525909730872466130141394507778449633277167778186539644364978622178029593727855696817722078041244978761346107392264896482750170173534273583528190740674987560509479599421207372398936501605949655486605495740805438729071419187491631464705 (-424123033768749/97656250000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p62_6_3 : ReplayLeaf 32 10 := (decodeReplayLeaf 16 3445593755858820178373488230943784652863709265539291217112263119211154939846297373628808223380149822993560939853640382625539170662628734572239390065821745431112230596126635308638157656596636884246704983491359062264700239598429059970901608484159616 (-198426089167698339/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p62_6_4 : ReplayLeaf 32 10 := (decodeReplayLeaf 16 3226974229048704908988467819574377653355008663014418895925760287181078071757496315902721204048901363037927985655087216994259041640230580866146112011168385431020878702949487376971605249878510010316223382644053793115142587910218351128130932696363138 (-185836150316123007/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p62_6_5 : ReplayLeaf 32 10 := (decodeReplayLeaf 16 3567445702778551701715918535314274042776100399787113991889383337904918413146722823039796016953168391384623162169372621071043492871753144385244131011632074406992122773650518160805453281544786107681664446230924522987915925695850907280209371623420034 (-205443342809850279/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p62_6_6 : ReplayLeaf 32 10 := (decodeReplayLeaf 16 3653536124558286978121308096201924648126185501612500399904319938549870910128370009766238206873003054682078101848097452633235407375019851129057152524022902007770520988516516494723086084904010344627613674709510766762140712466827365514361398119526528 (-210401148032100537/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p62_6_7 : ReplayLeaf 32 10 := (decodeReplayLeaf 16 3781289915424400092462298134714123977137484058708106059615561056576318283637570677187581900201547630806136241708722981570572178985749203478687196913949204669414032045108586336133140438683316134325548761049072747928089812955151556290482391836688516 (-43551656240219583/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p62_6_8 : ReplayLeaf 32 10 := (decodeReplayLeaf 16 3789752068537557720285815316674565018195587503280176253940505026050127183506511033599432613024965826270180855219584872923258071192824398202629448487877839961432901876333254160443402567913735601128453370468247770115395351605870806647152124022214790 (-10912280146813437/2500000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p62_6 : ChartTree 32 10 :=
  .split 2 true
    (.split 2 false
      (.split 0 false
        (.split 0 true
          (.split 1 true
            (.split 1 false
              (.split 2 true
                (.split 0 false
                  (.leaf leaf_Hlawka330_advB2Span2Cap64p62_6_0)
                  (.leaf leaf_Hlawka330_advB2Span2Cap64p62_6_1))
                (.leaf leaf_Hlawka330_advB2Span2Cap64p62_6_2))
              (.leaf leaf_Hlawka330_advB2Span2Cap64p62_6_3))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p62_6_4))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p62_6_5))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p62_6_6))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p62_6_7))
    (.leaf leaf_Hlawka330_advB2Span2Cap64p62_6_8)

private theorem support_Hlawka330_advB2Span2Cap64p62_6 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p62_6.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p62_6_0_valid : leaf_Hlawka330_advB2Span2Cap64p62_6_0.Valid model_Hlawka330_advB2Span2Cap64p62_6 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_6) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p62_6_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p62_6_1_valid : leaf_Hlawka330_advB2Span2Cap64p62_6_1.Valid model_Hlawka330_advB2Span2Cap64p62_6 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_6) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p62_6_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p62_6_2_valid : leaf_Hlawka330_advB2Span2Cap64p62_6_2.Valid model_Hlawka330_advB2Span2Cap64p62_6 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_6) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p62_6_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p62_6_3_valid : leaf_Hlawka330_advB2Span2Cap64p62_6_3.Valid model_Hlawka330_advB2Span2Cap64p62_6 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p62_6_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p62_6_4_valid : leaf_Hlawka330_advB2Span2Cap64p62_6_4.Valid model_Hlawka330_advB2Span2Cap64p62_6 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_6) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p62_6_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p62_6_5_valid : leaf_Hlawka330_advB2Span2Cap64p62_6_5.Valid model_Hlawka330_advB2Span2Cap64p62_6 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p62_6_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p62_6_6_valid : leaf_Hlawka330_advB2Span2Cap64p62_6_6.Valid model_Hlawka330_advB2Span2Cap64p62_6 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_6) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p62_6_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p62_6_7_valid : leaf_Hlawka330_advB2Span2Cap64p62_6_7.Valid model_Hlawka330_advB2Span2Cap64p62_6 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_6) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p62_6_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p62_6_8_valid : leaf_Hlawka330_advB2Span2Cap64p62_6_8.Valid model_Hlawka330_advB2Span2Cap64p62_6 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_6) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p62_6_8 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p62_6 : tree_Hlawka330_advB2Span2Cap64p62_6.Valid model_Hlawka330_advB2Span2Cap64p62_6 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p62_6_0_valid,leaf_Hlawka330_advB2Span2Cap64p62_6_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p62_6_2_valid⟩,leaf_Hlawka330_advB2Span2Cap64p62_6_3_valid⟩,leaf_Hlawka330_advB2Span2Cap64p62_6_4_valid⟩,leaf_Hlawka330_advB2Span2Cap64p62_6_5_valid⟩,leaf_Hlawka330_advB2Span2Cap64p62_6_6_valid⟩,leaf_Hlawka330_advB2Span2Cap64p62_6_7_valid⟩,leaf_Hlawka330_advB2Span2Cap64p62_6_8_valid⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p62_6 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p62_6.orders model_Hlawka330_advB2Span2Cap64p62_6.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p62_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p62_6.orders model_Hlawka330_advB2Span2Cap64p62_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p62_6.orders model_Hlawka330_advB2Span2Cap64p62_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p62_6.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p62_6_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p62_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p62_6_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p62_6_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p62_6_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p62_0_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p62_1_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p62_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p62_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p62_1_1_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p62_6.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p62_6.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p62_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p62_6.signs i (model_Hlawka330_advB2Span2Cap64p62_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p62_6 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p62_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p62_6 valid_Hlawka330_advB2Span2Cap64p62_6

private def model_Hlawka330_advB2Span2Cap64p62_7 : ChartReplay 128 6 0 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 118790682821082276915911948879883358288677680570638411324276486229203755033184284485441123416465704516939145390351060040148753615834626654486452460630587481 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p62_7_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 3832632923290428214023458348644667243807199435401903165073397186686778292452664630648817163310585640337630115731543778127618742245915430571700916309652597537281933950240638307315599781938391240910983502335790642694898400459868719858093398964355106 (-220715044434361539/50000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p62_7 : ChartTree 6 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p62_7_0

private theorem support_Hlawka330_advB2Span2Cap64p62_7 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p62_7.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p62_7_0_valid : leaf_Hlawka330_advB2Span2Cap64p62_7_0.Valid model_Hlawka330_advB2Span2Cap64p62_7 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_7) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p62_7_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p62_7 : tree_Hlawka330_advB2Span2Cap64p62_7.Valid model_Hlawka330_advB2Span2Cap64p62_7 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p62_7_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p62_7 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p62_7.orders model_Hlawka330_advB2Span2Cap64p62_7.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p62_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p62_7.orders model_Hlawka330_advB2Span2Cap64p62_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p62_7.orders model_Hlawka330_advB2Span2Cap64p62_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p62_7.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p62_7.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p62_7.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p62_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p62_7.signs i (model_Hlawka330_advB2Span2Cap64p62_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p62_7 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p62_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p62_7 valid_Hlawka330_advB2Span2Cap64p62_7
private def model_Hlawka330_advB2Span2Cap64p62_8 : ChartReplay 128 11 3 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 280784653140300121863703689121198261632675355451079503223901536886524658266472701841964561049698203792176711377650273449149226580059729767611269049471122003309920560312885539441489327973349547847999694578481182030602154793038194385384890466811265794682800703654799681452190771462457350 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p62_0_2,cap_Hlawka330_advB2Span2Cap64p62_1_1,cap_Hlawka330_advB2Span2Cap64p62_0_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p62_8_0 : ReplayLeaf 11 3 := (decodeReplayLeaf 16 3829066968150062508647913038009120201907867939474080772703262496664520337347083756088917887085356437069727633996736473006344418025530615522801584714557962787798839055523646400013023664527051056335152592312688307679457071526051107287136276831469824 (-44101936762911513/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p62_8_1 : ReplayLeaf 11 3 := (decodeReplayLeaf 16 3686054754647803355707969290013313072122060653004994242025546639750594420729077321621337608291028903657131508278106536290634285715127665704160411541985219547491720596943573285202058035872714472239592936346371039185371903317630311574202940342599938 (-1061369234760314026989/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p62_8 : ChartTree 11 3 :=
  .split 0 false
    (.leaf leaf_Hlawka330_advB2Span2Cap64p62_8_0)
    (.leaf leaf_Hlawka330_advB2Span2Cap64p62_8_1)

private theorem support_Hlawka330_advB2Span2Cap64p62_8 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p62_8.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p62_8_0_valid : leaf_Hlawka330_advB2Span2Cap64p62_8_0.Valid model_Hlawka330_advB2Span2Cap64p62_8 ((tailRatioRanges (1:ℚ)).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_8) (R:=(tailRatioRanges (1:ℚ)).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p62_8_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p62_8_1_valid : leaf_Hlawka330_advB2Span2Cap64p62_8_1.Valid model_Hlawka330_advB2Span2Cap64p62_8 ((tailRatioRanges (1:ℚ)).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_8) (R:=(tailRatioRanges (1:ℚ)).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p62_8_1 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p62_8 : tree_Hlawka330_advB2Span2Cap64p62_8.Valid model_Hlawka330_advB2Span2Cap64p62_8 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_Hlawka330_advB2Span2Cap64p62_8_0_valid,leaf_Hlawka330_advB2Span2Cap64p62_8_1_valid⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p62_8 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p62_8.orders model_Hlawka330_advB2Span2Cap64p62_8.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p62_8,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p62_8.orders model_Hlawka330_advB2Span2Cap64p62_8.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p62_8.orders model_Hlawka330_advB2Span2Cap64p62_8.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p62_8.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p62_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p62_1_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p62_0_4_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p62_8.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p62_8.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p62_8,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p62_8.signs i (model_Hlawka330_advB2Span2Cap64p62_8.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p62_8 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p62_8,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p62_8 valid_Hlawka330_advB2Span2Cap64p62_8
private def model_Hlawka330_advB2Span2Cap64p62_9 : ChartReplay 128 21 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 672490134451681324359614746718224345849385494637265070604161218365442777989218277123546305557319843981025503321469120366060027557010614438847332896933920408647345693262393864901546540553585218899783745605436067217981883858801093466512926218735290066508840365467227162989770841256385265488467271631472116791659243669443055368075113071065861760592762913107512496189554275684767861504433372575692913265943207423908089696457918375169537277866379253652425972896985159465721700763288289074631019380218836465178139276530934616659218407144462052721699 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p62_1_1,cap_Hlawka330_advB2Span2Cap64p62_0_0,cap_Hlawka330_advB2Span2Cap64p62_0_3,cap_Hlawka330_advB2Span2Cap64p62_0_2,cap_Hlawka330_advB2Span2Cap64p62_0_6,cap_Hlawka330_advB2Span2Cap64p62_1_3,cap_Hlawka330_advB2Span2Cap64p62_0_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p62_9_0 : ReplayLeaf 21 7 := (decodeReplayLeaf 16 3829695298275704806520275559664225242804293022891760324213420248114090117744306811257114368798466886423604164475229363029003981934562780788162698024333483421176770725117389111660051558576172910368029477368108045748836370219981824290228709440876800 (-2205458677502619711339/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p62_9_1 : ReplayLeaf 21 7 := (decodeReplayLeaf 16 3517643162528106600668656600237779038525559550189726079875284475915286449205932445338180935965794112330593800479332460359921919343789826437939925512451717397234023483776023638662830993800393576384981975168003495012118826406443732175246663764242562 (-1012876503199503/250000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p62_9_2 : ReplayLeaf 21 7 := (decodeReplayLeaf 16 3674063268379799116023845863790319549655944113737710360364915953381128969240567272103900417810130495851945053311948168789445394722538643869757294375921706108760713570760127048283701206414227118793677157317697911576954736236159027300827614949351552 (-26447909375725923/6250000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p62_9_3 : ReplayLeaf 21 7 := (decodeReplayLeaf 16 3544856397352875505600994184077348984294445806537253598620305805196154584029174323400564259002578087040266163475088666715710383884771338549861175018933507571777688702276111146553273375771935752076296058115096840302951916736567368987475700384129154 (-20414246293488147/5000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p62_9_4 : ReplayLeaf 21 7 := (decodeReplayLeaf 16 3651105112358873487464198199023605810240645798628777220213627598050181398438155482599625216042504039789118845416817910924642481249139493179151044219782586008130187377151828386700075430742889293122426399332855905053729789749996927191940321459552386 (-26282644048924893/6250000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p62_9 : ChartTree 21 7 :=
  .split 1 false
    (.split 2 true
      (.split 2 false
        (.split 1 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p62_9_0)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p62_9_1))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p62_9_2))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p62_9_3))
    (.leaf leaf_Hlawka330_advB2Span2Cap64p62_9_4)

private theorem support_Hlawka330_advB2Span2Cap64p62_9 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p62_9.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p62_9_0_valid : leaf_Hlawka330_advB2Span2Cap64p62_9_0.Valid model_Hlawka330_advB2Span2Cap64p62_9 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p62_9_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p62_9_1_valid : leaf_Hlawka330_advB2Span2Cap64p62_9_1.Valid model_Hlawka330_advB2Span2Cap64p62_9 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p62_9_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p62_9_2_valid : leaf_Hlawka330_advB2Span2Cap64p62_9_2.Valid model_Hlawka330_advB2Span2Cap64p62_9 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_9) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p62_9_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p62_9_3_valid : leaf_Hlawka330_advB2Span2Cap64p62_9_3.Valid model_Hlawka330_advB2Span2Cap64p62_9 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_9) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p62_9_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p62_9_4_valid : leaf_Hlawka330_advB2Span2Cap64p62_9_4.Valid model_Hlawka330_advB2Span2Cap64p62_9 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_9) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p62_9_4 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p62_9 : tree_Hlawka330_advB2Span2Cap64p62_9.Valid model_Hlawka330_advB2Span2Cap64p62_9 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p62_9_0_valid,leaf_Hlawka330_advB2Span2Cap64p62_9_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p62_9_2_valid⟩,leaf_Hlawka330_advB2Span2Cap64p62_9_3_valid⟩,leaf_Hlawka330_advB2Span2Cap64p62_9_4_valid⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p62_9 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p62_9.orders model_Hlawka330_advB2Span2Cap64p62_9.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p62_9,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p62_9.orders model_Hlawka330_advB2Span2Cap64p62_9.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p62_9.orders model_Hlawka330_advB2Span2Cap64p62_9.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p62_9.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p62_1_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p62_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p62_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p62_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p62_0_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p62_1_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p62_0_4_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p62_9.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p62_9.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p62_9,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p62_9.signs i (model_Hlawka330_advB2Span2Cap64p62_9.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p62_9 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p62_9,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p62_9 valid_Hlawka330_advB2Span2Cap64p62_9
private def model_Hlawka330_advB2Span2Cap64p62_10 : ChartReplay 128 37 10 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 1874825880842970068610835830626554614192638399886361373204986425937683124325052089643455644214116304405366325484051490058649434396510530214938794437839946332695799973451542720982098147125497548748432918736061856500374263736101567869699458630510737361650600342027553198493285628773212099993150501614824849354450257163275961633944994782787293281781980947212861407230702228779875331348785525091243895304579620432549716948317451771831139037920745992377853769228417824663768972528568573009960400938991220203821517789401479407870053757044657519455835404178393302846397947740547975120554472732367702193825293400517981054393647621787964649979521742390254540199116590058742129979106477808405825378641872670117510950841242712345808580807609929179747732316532482756955058318891074074744580338497960449199530852354229947777721093896127185055582666843446109637297428489141118047150413863760589113305458135383582049060091569977921152213980859119351924325917713710969740433 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p62_0_0,cap_Hlawka330_advB2Span2Cap64p62_6_0,cap_Hlawka330_advB2Span2Cap64p62_6_3,cap_Hlawka330_advB2Span2Cap64p62_0_6,cap_Hlawka330_advB2Span2Cap64p62_1_3,cap_Hlawka330_advB2Span2Cap64p62_1_1,cap_Hlawka330_advB2Span2Cap64p62_0_3,cap_Hlawka330_advB2Span2Cap64p62_0_2,cap_Hlawka330_advB2Span2Cap64p62_0_4,cap_Hlawka330_advB2Span2Cap64p62_0_1]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p62_10_0 : ReplayLeaf 37 10 := (decodeReplayLeaf 16 3833513543993401093332138578175995490707230223270450333732083668507660449411930888228638967777511630974563229311262940915467346032021278552406397847424303119281663608329335116953326278033756881884496819865447180106738544582882042611989276026433666 (-172473246255339/39062500000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p62_10_1 : ReplayLeaf 37 10 := (decodeReplayLeaf 16 3793338939363819558238549378931192006065538120040730750176928804577865588711452803508306074851297429485574901064474619566649774945083737499218631944668781068401615481691036243089662194679039195288262448020514236040500448865333864717329130722295938 (-109226083336905351/25000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p62_10_2 : ReplayLeaf 37 10 := (decodeReplayLeaf 16 3472532534167654433306372144154674974052443022487160110618093592952649205004707596547030579835034594324337765327084740025746019266308457777398212960862627002039956255613420311083294433859499754340308393064361422706838678558803290935333031910293632 (-99988725907874997/25000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p62_10_3 : ReplayLeaf 37 10 := (decodeReplayLeaf 16 3237109376564299717560832160576382746889437248330691873255685782287224108250249189126881231235572314589535753564666761477626361118561513159761412839743903146722880858819326780184764705558009775140182374739073143932505831036035435778137611783143554 (-37283963737082247/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p62_10_4 : ReplayLeaf 37 10 := (decodeReplayLeaf 16 3576776677334768675433949381961101361511329548530781070368967478395945515868654266395350384671282381498816102806784179529427535316412643074297384312335299315650399139799197039734534832853860160030083831364531205161055339778478902451053550641332352 (-205980700235492199/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p62_10_5 : ReplayLeaf 37 10 := (decodeReplayLeaf 16 3706617374389853498648689027273781068644528464452652929803660606336336973102145851990084238895723353073107064888645823677538736208110959642259446842047140184983300973686841207992966741693912540736353905199498178989066757985260259694454547281633410 (-213458010981808719/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p62_10_6 : ReplayLeaf 37 10 := (decodeReplayLeaf 16 3740339763413025453868298506120537265675256644580197819030018630809863709386468626166151441421712703057010384603420172970964864828509158385140884906304526053414014884534670616665928091179996390734547860819900163789360972421047062301594663889932416 (-10770001446587721/2500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p62_10_7 : ReplayLeaf 37 10 := (decodeReplayLeaf 16 3792622127812285721470077284663844687134557466871545898053782228051650034871558465749387746699840807299883586018475492193951775701683493396129321036725467403740862535301727146185363981156626380681236293065795156417577432773735497412106253079703682 (-1365068017147389/312500000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p62_10 : ChartTree 37 10 :=
  .split 2 true
    (.split 1 false
      (.split 2 false
        (.split 1 true
          (.split 0 true
            (.split 0 false
              (.split 2 false
                (.leaf leaf_Hlawka330_advB2Span2Cap64p62_10_0)
                (.leaf leaf_Hlawka330_advB2Span2Cap64p62_10_1))
              (.leaf leaf_Hlawka330_advB2Span2Cap64p62_10_2))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p62_10_3))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p62_10_4))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p62_10_5))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p62_10_6))
    (.leaf leaf_Hlawka330_advB2Span2Cap64p62_10_7)

private theorem support_Hlawka330_advB2Span2Cap64p62_10 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p62_10.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p62_10_0_valid : leaf_Hlawka330_advB2Span2Cap64p62_10_0.Valid model_Hlawka330_advB2Span2Cap64p62_10 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_10) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p62_10_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p62_10_1_valid : leaf_Hlawka330_advB2Span2Cap64p62_10_1.Valid model_Hlawka330_advB2Span2Cap64p62_10 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_10) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p62_10_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p62_10_2_valid : leaf_Hlawka330_advB2Span2Cap64p62_10_2.Valid model_Hlawka330_advB2Span2Cap64p62_10 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_10) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p62_10_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p62_10_3_valid : leaf_Hlawka330_advB2Span2Cap64p62_10_3.Valid model_Hlawka330_advB2Span2Cap64p62_10 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_10) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p62_10_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p62_10_4_valid : leaf_Hlawka330_advB2Span2Cap64p62_10_4.Valid model_Hlawka330_advB2Span2Cap64p62_10 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p62_10_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p62_10_5_valid : leaf_Hlawka330_advB2Span2Cap64p62_10_5.Valid model_Hlawka330_advB2Span2Cap64p62_10 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_10) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p62_10_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p62_10_6_valid : leaf_Hlawka330_advB2Span2Cap64p62_10_6.Valid model_Hlawka330_advB2Span2Cap64p62_10 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_10) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p62_10_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p62_10_7_valid : leaf_Hlawka330_advB2Span2Cap64p62_10_7.Valid model_Hlawka330_advB2Span2Cap64p62_10 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_10) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p62_10_7 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p62_10 : tree_Hlawka330_advB2Span2Cap64p62_10.Valid model_Hlawka330_advB2Span2Cap64p62_10 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p62_10_0_valid,leaf_Hlawka330_advB2Span2Cap64p62_10_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p62_10_2_valid⟩,leaf_Hlawka330_advB2Span2Cap64p62_10_3_valid⟩,leaf_Hlawka330_advB2Span2Cap64p62_10_4_valid⟩,leaf_Hlawka330_advB2Span2Cap64p62_10_5_valid⟩,leaf_Hlawka330_advB2Span2Cap64p62_10_6_valid⟩,leaf_Hlawka330_advB2Span2Cap64p62_10_7_valid⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p62_10 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p62_10.orders model_Hlawka330_advB2Span2Cap64p62_10.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p62_10,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p62_10.orders model_Hlawka330_advB2Span2Cap64p62_10.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p62_10.orders model_Hlawka330_advB2Span2Cap64p62_10.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p62_10.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p62_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p62_6_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p62_6_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p62_0_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p62_1_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p62_1_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p62_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p62_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p62_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p62_0_1_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p62_10.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p62_10.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p62_10,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p62_10.signs i (model_Hlawka330_advB2Span2Cap64p62_10.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p62_10 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p62_10,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p62_10 valid_Hlawka330_advB2Span2Cap64p62_10

private def model_Hlawka330_advB2Span2Cap64p62_11 : ChartReplay 128 5 0 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 1504182411935583584307427853564610798534198196718096949871459378838754753420935384194107932786514992439264814324412886428673298344 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p62_11_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 16 3829004377373960722852113449070076827619367632170964386892199076530331125041176734738058924216121234179714768345481528068949049477943688632704191900629332505552406700265252053089893471833427449572369325102177246642026890942653753615120886552715298 (-220506077651950077/50000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p62_11 : ChartTree 5 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p62_11_0

private theorem support_Hlawka330_advB2Span2Cap64p62_11 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p62_11.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p62_11_0_valid : leaf_Hlawka330_advB2Span2Cap64p62_11_0.Valid model_Hlawka330_advB2Span2Cap64p62_11 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_11) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p62_11_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p62_11 : tree_Hlawka330_advB2Span2Cap64p62_11.Valid model_Hlawka330_advB2Span2Cap64p62_11 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p62_11_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p62_11 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p62_11.orders model_Hlawka330_advB2Span2Cap64p62_11.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p62_11,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p62_11.orders model_Hlawka330_advB2Span2Cap64p62_11.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p62_11.orders model_Hlawka330_advB2Span2Cap64p62_11.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p62_11.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p62_11.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p62_11.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p62_11,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p62_11.signs i (model_Hlawka330_advB2Span2Cap64p62_11.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p62_11 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p62_11,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p62_11 valid_Hlawka330_advB2Span2Cap64p62_11
private def model_Hlawka330_advB2Span2Cap64p62_12 : ChartReplay 128 10 3 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 1376405155113771105576933768558087272132372795028282614204321158227370982882148535140782881852818286837700410539083516590998175967574407885820450201176707583042969764426929459618865185705471087575809553365587817593938076933162813821793440552802581021450561013 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p62_1_1,cap_Hlawka330_advB2Span2Cap64p62_0_2,cap_Hlawka330_advB2Span2Cap64p62_0_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p62_12_0 : ReplayLeaf 10 3 := (decodeReplayLeaf 16 3814372201108947138327139159199173200574276150122295438445070898102590041899863247054797880846616021661239343604192398004260949139539730915005125505858333983284735339414018479505680850922190620616938564060381927710838044766722400947800868865384576 (-2196634353188536344591/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p62_12_1 : ReplayLeaf 10 3 := (decodeReplayLeaf 16 3558707426145849983095787442087248192379118694536192484167804631433687644898889814304044550506196623290979265475014387984701696440373822750539947618548783504490408517775196373743718818160051655884322648567949906516317425769726115302011394258710784 (-110294942110658560689/25000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p62_12 : ChartTree 10 3 :=
  .split 2 false
    (.leaf leaf_Hlawka330_advB2Span2Cap64p62_12_0)
    (.leaf leaf_Hlawka330_advB2Span2Cap64p62_12_1)

private theorem support_Hlawka330_advB2Span2Cap64p62_12 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p62_12.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p62_12_0_valid : leaf_Hlawka330_advB2Span2Cap64p62_12_0.Valid model_Hlawka330_advB2Span2Cap64p62_12 ((tailRatioRanges (1:ℚ)).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_12) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p62_12_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p62_12_1_valid : leaf_Hlawka330_advB2Span2Cap64p62_12_1.Valid model_Hlawka330_advB2Span2Cap64p62_12 ((tailRatioRanges (1:ℚ)).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p62_12) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p62_12_1 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p62_12 : tree_Hlawka330_advB2Span2Cap64p62_12.Valid model_Hlawka330_advB2Span2Cap64p62_12 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_Hlawka330_advB2Span2Cap64p62_12_0_valid,leaf_Hlawka330_advB2Span2Cap64p62_12_1_valid⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p62_12 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p62_12.orders model_Hlawka330_advB2Span2Cap64p62_12.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p62_12,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p62_12.orders model_Hlawka330_advB2Span2Cap64p62_12.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p62_12.orders model_Hlawka330_advB2Span2Cap64p62_12.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p62_12.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p62_1_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p62_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p62_0_4_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p62_12.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p62_12.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p62_12,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p62_12.signs i (model_Hlawka330_advB2Span2Cap64p62_12.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p62_12 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p62_12,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p62_12 valid_Hlawka330_advB2Span2Cap64p62_12
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (17/5 : ℝ)≤p) (hb : p≤(69/20 : ℝ))
    (i : Fin 13) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 13 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 13 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![true,true,false]],![![true,true,true],![false,false,true],![true,false,false]],![![true,true,true],![false,false,true],![false,true,false]],![![true,true,true],![false,false,true],![false,false,false]],![![true,true,true],![false,false,false],![true,true,true]],![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![false,false,false]]]
    OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p62_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p62_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p62_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p62_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p62_4 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p62_5 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p62_6 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p62_7 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p62_8 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p62_9 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p62_10 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p62_11 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p62_12 p ha hb X h

#print axioms solution
