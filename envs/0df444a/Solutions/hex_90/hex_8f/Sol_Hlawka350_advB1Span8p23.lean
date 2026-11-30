-- Prove2me | solution 1 for Hlawka350.advB1Span8p23
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:20:54.405133+00:00
-- url     : https://prove2.me/submissions/520af322-eab6-4a85-98d3-7f008383352a

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerB1Span8N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10216994161888, 10216994161891), (10435276160345, 10435276160348), (10654833951583, 10654833951586),
  (10875655783062, 10875655783065), (11097730182258, 11097730182261), (11321045946013, 11321045946016), (11545592130443, 11545592130446),
  (11771358041364, 11771358041367), (11998333225189, 11998333225192), (12226507460289, 12226507460292), (12455870748772, 12455870748775),
  (12686413308658, 12686413308661), (12918125566432, 12918125566435), (13150998149940, 13150998149943), (13385021881624, 13385021881627),
  (13620187772061, 13620187772064), (13856487013800, 13856487013803), (14093910975466, 14093910975469), (14332451196135, 14332451196138),
  (14572099379949, 14572099379952), (14812847390963, 14812847390966), (15054687248215, 15054687248218), (15297611120997, 15297611121000),
  (15541611324335, 15541611324338), (15786680314642, 15786680314645), (16032810685556, 16032810685559), (16279995163943, 16279995163946),
  (16528226606060, 16528226606063), (16777497993866, 16777497993869), (17027802431485, 17027802431488), (17279133141793, 17279133141796),
  (17531483463147, 17531483463150), (17784846846230, 17784846846233), (18039216851017, 18039216851020), (18294587143849, 18294587143852),
  (18550951494624, 18550951494627), (18808303774077, 18808303774080), (19066637951166, 19066637951169), (19325948090550, 19325948090553),
  (19586228350152, 19586228350155), (19847472978808, 19847472978811), (20109676314003, 20109676314006), (20372832779674, 20372832779677),
  (20636936884098, 20636936884101), (20901983217843, 20901983217846), (21167966451787, 21167966451790), (21434881335213, 21434881335216),
  (21702722693950, 21702722693953), (21971485428588, 21971485428591), (22241164512742, 22241164512745), (22511754991375, 22511754991378),
  (22783251979169, 22783251979172), (23055650658958, 23055650658961), (23328946280192, 23328946280195), (23603134157469, 23603134157472),
  (23878209669089, 23878209669092), (24154168255673, 24154168255676), (24431005418811, 24431005418814), (24708716719748, 24708716719751),
  (24987297778122, 24987297778125), (25266744270722, 25266744270725), (25547051930295, 25547051930298), (25828216544385, 25828216544388),
  (26110233954195, 26110233954198)
]

def supportGridAdverse375BLowerB1Span8N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerB1Span8N64[i.val]!⟩

theorem supportGridValidAdverse375BLowerB1Span8N64 : supportGridAdverse375BLowerB1Span8N64.Valid (18/13:ℚ) (18/13:ℚ) := by
  decide +kernel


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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (71/20 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (43123633421/200000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (183852673621/1250000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (243123633421/200000000000 : ℝ) ^ (71/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(243123633421/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(71/20:ℚ)) ⟨243123633421, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6813501530009/5000000000000 : ℝ) ^ (71/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6813501530009/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(71/20:ℚ)) ⟨6813501530009, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (71/20 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(25843/20000:ℚ),(257049/125000:ℚ),(733837/1000000:ℚ),(43123633421/200000000000:ℚ),(183852673621/1250000000000:ℚ)⟩
private def cap_adv350B1Span8_68_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(819191/100000000:ℚ),(4669327/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_68_0_valid : cap_adv350B1Span8_68_0.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_68_0) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_68_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(4669327/100000000:ℚ),(4669327/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_68_1_valid : cap_adv350B1Span8_68_1.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_68_1) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_68_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4903746592293/5000000000000:ℚ),(1064933/12500000:ℚ),(4645997/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_68_2_valid : cap_adv350B1Span8_68_2.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_68_2) (p:=(71/20:ℚ)) (caps:=![⟨(2277912577/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_68_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4155375536371/5000000000000:ℚ),(19227153/50000000:ℚ),(4412459/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_68_3_valid : cap_adv350B1Span8_68_3.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_68_3) (p:=(71/20:ℚ)) (caps:=![⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_68_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(21561817/100000000:ℚ),(4669327/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_68_4_valid : cap_adv350B1Span8_68_4.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_68_4) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_68_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4155375536371/5000000000000:ℚ),(4412459/100000000:ℚ),(19227153/50000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_68_5_valid : cap_adv350B1Span8_68_5.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_68_5) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_68_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3380962111371/5000000000000:ℚ),(36921651/100000000:ℚ),(36921651/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_68_6_valid : cap_adv350B1Span8_68_6.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_68_6) (p:=(71/20:ℚ)) (caps:=![⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_68_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(4669327/100000000:ℚ),(21561817/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_68_7_valid : cap_adv350B1Span8_68_7.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_68_7) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_68_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(166215021421/200000000000:ℚ),(4133411/20000000:ℚ),(19227153/50000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_68_8_valid : cap_adv350B1Span8_68_8.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_68_8) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B1Span8_68 : ChartReplay 64 120 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 21692078388860073466264905718623838507815332683966251786939885580272834318356108015728643528175315145822602024742745599916163402909778756607262052508040929099266540899964261085918917535766995728271442375345645669023145453936824471638768199953231448078856177841656989919073833787156100272189485821943070362618145616552375877728183628003658872091652117972246208854042153087205345434060095409041914828521887738337910947313128228112829578889440067902944259867012840691355822359042236035705707267801144173485880717271415958946870690752655029398457196578158953490993011873295613741925080070883998791866651588119483498119282034627626751297639521810583138966908579951130166187444976204900090739105411954874102901849911115117991392514743522612477835194229086298071979212861702384995811142033385604105521188305245330636514444643349916343549661524648649945989292194387862610096009371374199530394027929586832284000887113815628230520630351041095320998620893598434390787539193475473466743148497523704531048298174331673672831740461975273068162434332523731434161580986348006920834097782832486923889383688194533514408136044990298178853978552492679317083699550805636786806745302111929316070638995251631258226129305489761729372935592409657089856326826013045349582114897512572360699079273330711968757567860410377185655169017018592070126539214619221543846439849476725160662133826257365391988039463363185004273547434241889897839391561099675497563394592096644971425809261660525363738032225516609292151924640973019465419549249822579840769102438498365368297032193392726655989495139855762481377702259343184626323353497361979337808817528392918696219504162670518309671922312905529233394775198090294126216208509319822578282900729507516730413811368086248114739575983971573105719805871383273486674439041563326590647619418637952675983539105768871460069142241514441419050853446007522348946707192460404089846670153098468212189324353707317283848776538655789812465828357087459938527111372603457711312852290143803868683721079498787068449361441869336391588399862038752026621474699248343574208420445110101682538906149156878070417612226689551609871814799525354405917415990658126076774620842515714828615941898483847110872095118811802059865101681728064388568684968859388232812180730166951381934129634747038600845703276528545031035220994090107427033817587392030556145436111427977573203167730008258406420007767415054842448531865175777079203773655872138811353839594380596977546496636990813213535808314465169169039671258904434154697758992236396556174327731175034510574386506592200846688684764021784985566756220063325949941717950729967928937680303485610077162147181250986463349246862214772826591989275494632014714613076938427483486353405207923449812113568069511674612568501191772356217503072880509141865187572443422543833315052102462855703260857298212443029436880183227088504952236383730489730002405204190723799859808303318272815989468917752082444443130618342184496037684651148768932513115263031068093529357225001331630993166769112097877904464871314201394074349010891294560212295961893112957429501110899425019746130888781965415795492750641743317013576981 j.val
  caps := ![cap_adv350B1Span8_68_0,cap_adv350B1Span8_68_1,cap_adv350B1Span8_68_2,cap_adv350B1Span8_68_3,cap_adv350B1Span8_68_4,cap_adv350B1Span8_68_5,cap_adv350B1Span8_68_6,cap_adv350B1Span8_68_7,cap_adv350B1Span8_68_8]
  extra := asRow 0 0

private def leaf_adv350B1Span8_68_0 : ReplayLeaf 120 9 := (decodeReplayLeaf 16 4122754350272254926759044900186824210435830435658565129279938494438130761142975103232124372042167297012901542206716096090435699871208379172576377124354168299184200232231715119095974295185623775789056852618781008811231063270041680572327599164981504 (-47484531159253599/10000000000000000:ℚ) true)
private def leaf_adv350B1Span8_68_1 : ReplayLeaf 120 9 := (decodeReplayLeaf 16 4072556678072799386905132099144429346073240918784675168191507786073121804809183092466344616209999395837636279936904059271202292255185330762358203606271108828342949858637674460468649386321872483419688997366835089290787444790348351304388063334498432 (-234531852440205417/50000000000000000:ℚ) true)
private def leaf_adv350B1Span8_68_2 : ReplayLeaf 120 9 := (decodeReplayLeaf 16 3987894331399749754293541289167723222905171489520296975668922306768818253541702346233383089620726941054498794360159822123253684080758125980766668038142891619265827637460665237405157217728227210968208081324720618892186766480603686423794141429334273 (-91862516857619223/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_68_3 : ReplayLeaf 120 9 := (decodeReplayLeaf 16 4075244070217769822788089462509605410315132441494654134939062131402984939065950286876260582871162495140069719882599030833372374043508476007249152890906704780579074190552372204879859378885085497328916487034234237169194816875696299451371969419772161 (-58671654931005864219/12500000000000000000:ℚ) true)
private def leaf_adv350B1Span8_68_4 : ReplayLeaf 120 9 := (decodeReplayLeaf 16 4018202254235454298182500255847326733219176980120785015978573773504280250576417960680210292242987030053941063901136464556524624492405572827136232984857540387505932110706527956301136098556917522824582693495483161410663713571238129092870944797225090 (-462803349983739537/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_68_5 : ReplayLeaf 120 9 := (decodeReplayLeaf 16 3939047479108512320800905588410313201697294330599284360060243119575816050847217733175581202601597002768144980972773215712005182782311119719029894220657839616053170441943967504724413107004829636758343267081699199842204225998350783008481255884980353 (-1161305072339139952503/250000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_68_6 : ReplayLeaf 120 9 := (decodeReplayLeaf 16 4036274058023647018334264577931578655009868197780923120124010038764189461033822701469843168680230072230976001972052094024622999600057944771567430323813296953617951168715834689286023516632125361617445491846516095405478363309709444885150349236732163 (-9297695936621487/2000000000000000:ℚ) true)
private def leaf_adv350B1Span8_68_7 : ReplayLeaf 120 9 := (decodeReplayLeaf 16 2645840986782810003176516528700312979412053805928624401462828628542476770656305238307360024226676714026727292813587659132603243079436513906475410309381853873889843883345491353747738279901864442424767881413677200080456110016519345721663728634577027 (-3738590081095203477/800000000000000000:ℚ) true)
private def leaf_adv350B1Span8_68_8 : ReplayLeaf 120 9 := (decodeReplayLeaf 16 2802862333951510568494118259540214007589485989003789300890175969273598150368022967750247758452054227547827634762736352843094249783214570647940033422459983517097343507703605723134646333874519007554162034754308254944052944827552637887517199794528518 (-591808479735845918553/125000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_68_9 : ReplayLeaf 120 9 := (decodeReplayLeaf 16 2989557256989124827936350440654998435035642731368952365280425593381653373654856089354216420922143642726258309765781362849651301455309779282935015042222504066853273674396683264951868667316117803141175317040687040515771815538575008063231233565651206 (-1181988636503792368467/250000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_68_10 : ReplayLeaf 120 9 := (decodeReplayLeaf 16 2641864532003920863778942835940456803517757836383697794287565491435375400232886780355802408249893890200188018824415003028753137670624861903264104659083581252569422589023214454309012791497456869112193248229658173031498550330058659349034674470760710 (-591618054579659230779/125000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_68_11 : ReplayLeaf 120 9 := (decodeReplayLeaf 16 4107808074061749192389110441539486758302880682542310237104565888943211135857390531921752999680250132116949279616266062641438707809527158765955042381118357222833319024373672881690681562047272010908810265960263901605402117670742866172339348806676609 (-47312385557722251/10000000000000000:ℚ) true)
private def leaf_adv350B1Span8_68_12 : ReplayLeaf 120 9 := (decodeReplayLeaf 16 3114903842551107034502050424465888101489802688670938032404610093737872304681612211631844176348099705578622469680213268886465084779370584833691861062350040870489245486490638508061031350322713000604665099137014518344552178116500564940759563469529217 (-2367013023359216162793/500000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_68_13 : ReplayLeaf 120 9 := (decodeReplayLeaf 16 3923787363421827756698536860929940642465126702064037088889759582002752297533368166261737268121185244927750149359851013882488711309464130694251050638722010165437294968372812665582709458744834854639417467304873649117842944009855097484232674811883651 (-47032043609673015711/10000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_68_14 : ReplayLeaf 120 9 := (decodeReplayLeaf 16 2394697099558273995506903055214399545270415365301828496500166663272702424428880103080101516592512151071439345832976086824012847299016770839829798239555296095917599710384671061931903998096902749319759156595024149923656777456486832305700611268591878 (-94741665846037842249/20000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_68_15 : ReplayLeaf 120 9 := (decodeReplayLeaf 16 1851073704560358642343638438054550893722725991921358657183677077299638005646711877677972763204531271275926955198824561213496994981095834752859032605011705707023812871550029112001459177684162989651767632835888874947761731037793048833131286323872006 (-296951550001063477809/62500000000000000000:ℚ) true)
private def leaf_adv350B1Span8_68_16 : ReplayLeaf 120 9 := (decodeReplayLeaf 16 3948132205975477210664107109478278822807454667578766257052705300849900571089069762245450728138729103012317560009962033014881069351355043454690210981025692125533065631404428315630864075231790134962943229018908993066936080772458655496885873024270599 (-454732917700335729/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_68_17 : ReplayLeaf 120 9 := (decodeReplayLeaf 16 3800113433652174647733282635096948370616193488963698774572762184678922527488462885942988657736415365017475281627207219990213609186961079904040460032612779444278584008751506291673853239995514608721087312290728886983607609014913184303486260364116097 (-472504730575423041/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_68_18 : ReplayLeaf 120 9 := (decodeReplayLeaf 16 3380842126329280515655505467230762939537942783522355706579184011782757166942136782638642315952591293824992461734266272801326724047512156968381874173416024865881747929340136895416524464879467254985404759976010950485274373215582289819749746385797251 (-233939435486658454731/50000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_68_19 : ReplayLeaf 120 9 := (decodeReplayLeaf 16 3343400704350032799380071673868599229558730745798897171578632887559588514296199484738633486657401209131541895746318638961112287457066176704057247318743358435611862491478734052538648975937548768857027800706934792797489186404582850178281035630436614 (-144875967255654956889/31250000000000000000:ℚ) true)
private def leaf_adv350B1Span8_68_20 : ReplayLeaf 120 9 := (decodeReplayLeaf 16 1571179813559726129922870237079008745499262207572587965253872407693556565792043514850039631521141629403975255643035366379554012621570301511795797524495247847507280249911927302559662718337529406725092165375000836315765252818552595109239182059471110 (-58978929309603447/12500000000000000:ℚ) true)

private def tree_adv350B1Span8_68 : ChartTree 120 9 :=
  .split 2 true
    (.split 1 true
      (.split 0 false
        (.split 0 true
          (.split 2 false
            (.split 1 false
              (.split 0 false
                (.leaf leaf_adv350B1Span8_68_0)
                (.leaf leaf_adv350B1Span8_68_1))
              (.leaf leaf_adv350B1Span8_68_2))
            (.leaf leaf_adv350B1Span8_68_3))
          (.split 2 false
            (.leaf leaf_adv350B1Span8_68_4)
            (.leaf leaf_adv350B1Span8_68_5)))
        (.split 0 true
          (.split 2 false
            (.leaf leaf_adv350B1Span8_68_6)
            (.leaf leaf_adv350B1Span8_68_7))
          (.split 2 false
            (.leaf leaf_adv350B1Span8_68_8)
            (.split 1 false
              (.leaf leaf_adv350B1Span8_68_9)
              (.leaf leaf_adv350B1Span8_68_10)))))
      (.split 0 false
        (.split 2 false
          (.leaf leaf_adv350B1Span8_68_11)
          (.leaf leaf_adv350B1Span8_68_12))
        (.split 0 true
          (.leaf leaf_adv350B1Span8_68_13)
          (.split 2 false
            (.leaf leaf_adv350B1Span8_68_14)
            (.leaf leaf_adv350B1Span8_68_15)))))
    (.split 0 false
      (.split 2 false
        (.leaf leaf_adv350B1Span8_68_16)
        (.leaf leaf_adv350B1Span8_68_17))
      (.split 0 true
        (.leaf leaf_adv350B1Span8_68_18)
        (.split 2 false
          (.leaf leaf_adv350B1Span8_68_19)
          (.leaf leaf_adv350B1Span8_68_20))))

private theorem support_adv350B1Span8_68 : ∀ j, ((model_adv350B1Span8_68.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_68_0_valid : leaf_adv350B1Span8_68_0.Valid model_adv350B1Span8_68 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_68) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false) leaf_adv350B1Span8_68_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_68_1_valid : leaf_adv350B1Span8_68_1.Valid model_adv350B1Span8_68 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_68) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_adv350B1Span8_68_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_68_2_valid : leaf_adv350B1Span8_68_2.Valid model_adv350B1Span8_68 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_68) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B1Span8_68_2 (by decide +kernel)
private theorem leaf_adv350B1Span8_68_3_valid : leaf_adv350B1Span8_68_3.Valid model_adv350B1Span8_68 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_68) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false true) leaf_adv350B1Span8_68_3 (by decide +kernel)
private theorem leaf_adv350B1Span8_68_4_valid : leaf_adv350B1Span8_68_4.Valid model_adv350B1Span8_68 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_68) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true).bisect 2 false false) leaf_adv350B1Span8_68_4 (by decide +kernel)
private theorem leaf_adv350B1Span8_68_5_valid : leaf_adv350B1Span8_68_5.Valid model_adv350B1Span8_68 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_68) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true).bisect 2 false true) leaf_adv350B1Span8_68_5 (by decide +kernel)
private theorem leaf_adv350B1Span8_68_6_valid : leaf_adv350B1Span8_68_6.Valid model_adv350B1Span8_68 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_68) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 2 false false) leaf_adv350B1Span8_68_6 (by decide +kernel)
private theorem leaf_adv350B1Span8_68_7_valid : leaf_adv350B1Span8_68_7.Valid model_adv350B1Span8_68 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_68) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 2 false true) leaf_adv350B1Span8_68_7 (by decide +kernel)
private theorem leaf_adv350B1Span8_68_8_valid : leaf_adv350B1Span8_68_8.Valid model_adv350B1Span8_68 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_68) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 2 false false) leaf_adv350B1Span8_68_8 (by decide +kernel)
private theorem leaf_adv350B1Span8_68_9_valid : leaf_adv350B1Span8_68_9.Valid model_adv350B1Span8_68 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_68) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 1 false false) leaf_adv350B1Span8_68_9 (by decide +kernel)
private theorem leaf_adv350B1Span8_68_10_valid : leaf_adv350B1Span8_68_10.Valid model_adv350B1Span8_68 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_68) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 1 false true) leaf_adv350B1Span8_68_10 (by decide +kernel)
private theorem leaf_adv350B1Span8_68_11_valid : leaf_adv350B1Span8_68_11.Valid model_adv350B1Span8_68 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_68) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false false).bisect 2 false false) leaf_adv350B1Span8_68_11 (by decide +kernel)
private theorem leaf_adv350B1Span8_68_12_valid : leaf_adv350B1Span8_68_12.Valid model_adv350B1Span8_68 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_68) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false false).bisect 2 false true) leaf_adv350B1Span8_68_12 (by decide +kernel)
private theorem leaf_adv350B1Span8_68_13_valid : leaf_adv350B1Span8_68_13.Valid model_adv350B1Span8_68 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_68) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false true).bisect 0 true false) leaf_adv350B1Span8_68_13 (by decide +kernel)
private theorem leaf_adv350B1Span8_68_14_valid : leaf_adv350B1Span8_68_14.Valid model_adv350B1Span8_68 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_68) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 2 false false) leaf_adv350B1Span8_68_14 (by decide +kernel)
private theorem leaf_adv350B1Span8_68_15_valid : leaf_adv350B1Span8_68_15.Valid model_adv350B1Span8_68 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_68) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 2 false true) leaf_adv350B1Span8_68_15 (by decide +kernel)
private theorem leaf_adv350B1Span8_68_16_valid : leaf_adv350B1Span8_68_16.Valid model_adv350B1Span8_68 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_68) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 2 false false) leaf_adv350B1Span8_68_16 (by decide +kernel)
private theorem leaf_adv350B1Span8_68_17_valid : leaf_adv350B1Span8_68_17.Valid model_adv350B1Span8_68 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_68) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 2 false true) leaf_adv350B1Span8_68_17 (by decide +kernel)
private theorem leaf_adv350B1Span8_68_18_valid : leaf_adv350B1Span8_68_18.Valid model_adv350B1Span8_68 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_68) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true false) leaf_adv350B1Span8_68_18 (by decide +kernel)
private theorem leaf_adv350B1Span8_68_19_valid : leaf_adv350B1Span8_68_19.Valid model_adv350B1Span8_68 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_68) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false false) leaf_adv350B1Span8_68_19 (by decide +kernel)
private theorem leaf_adv350B1Span8_68_20_valid : leaf_adv350B1Span8_68_20.Valid model_adv350B1Span8_68 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_68) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false true) leaf_adv350B1Span8_68_20 (by decide +kernel)

private theorem valid_adv350B1Span8_68 : tree_adv350B1Span8_68.Valid model_adv350B1Span8_68 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_adv350B1Span8_68_0_valid,leaf_adv350B1Span8_68_1_valid⟩,leaf_adv350B1Span8_68_2_valid⟩,leaf_adv350B1Span8_68_3_valid⟩,⟨leaf_adv350B1Span8_68_4_valid,leaf_adv350B1Span8_68_5_valid⟩⟩,⟨⟨leaf_adv350B1Span8_68_6_valid,leaf_adv350B1Span8_68_7_valid⟩,⟨leaf_adv350B1Span8_68_8_valid,⟨leaf_adv350B1Span8_68_9_valid,leaf_adv350B1Span8_68_10_valid⟩⟩⟩⟩,⟨⟨leaf_adv350B1Span8_68_11_valid,leaf_adv350B1Span8_68_12_valid⟩,⟨leaf_adv350B1Span8_68_13_valid,⟨leaf_adv350B1Span8_68_14_valid,leaf_adv350B1Span8_68_15_valid⟩⟩⟩⟩,⟨⟨leaf_adv350B1Span8_68_16_valid,leaf_adv350B1Span8_68_17_valid⟩,⟨leaf_adv350B1Span8_68_18_valid,⟨leaf_adv350B1Span8_68_19_valid,leaf_adv350B1Span8_68_20_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B1Span8_68 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_68.orders model_adv350B1Span8_68.signs := by
    simpa only [model_adv350B1Span8_68,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_68.orders model_adv350B1Span8_68.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_68.orders model_adv350B1Span8_68.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_68.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_68_0_valid
    · exact cap_adv350B1Span8_68_1_valid
    · exact cap_adv350B1Span8_68_2_valid
    · exact cap_adv350B1Span8_68_3_valid
    · exact cap_adv350B1Span8_68_4_valid
    · exact cap_adv350B1Span8_68_5_valid
    · exact cap_adv350B1Span8_68_6_valid
    · exact cap_adv350B1Span8_68_7_valid
    · exact cap_adv350B1Span8_68_8_valid
  have hExtra : model_adv350B1Span8_68.extra.eval (chartPoint p X)≤model_adv350B1Span8_68.extra.bound := by
    simp only [model_adv350B1Span8_68,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_68.signs i (model_adv350B1Span8_68.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_68 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_68,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_68 valid_adv350B1Span8_68
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (71/20 : ℝ)≤p) (hb : p≤(18/5 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,true],![true,true,true]]]
    OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B1Span8_68 p ha hb X h

#print axioms solution
