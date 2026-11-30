-- Prove2me | solution 1 for Hlawka330.advB1Span1p5
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:22:12.054406+00:00
-- url     : https://prove2.me/submissions/3d28ab32-ef40-421e-a5cf-8130a1d9d1d2

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B1Span1N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10222767677772, 10222767677775), (10446983114162, 10446983114165), (10672633567948, 10672633567951),
  (10899706599161, 10899706599164), (11128190057612, 11128190057615), (11358072072033, 11358072072036), (11589341039764, 11589341039767),
  (11821985616969, 11821985616972), (12055994709334, 12055994709337), (12291357463227, 12291357463230), (12528063257285, 12528063257288),
  (12766101694402, 12766101694405), (13005462594100, 13005462594103), (13246135985249, 13246135985252), (13488112099129, 13488112099132),
  (13731381362802, 13731381362805), (13975934392784, 13975934392787), (14221761988995, 14221761988998), (14468855128978, 14468855128981),
  (14717204962364, 14717204962367), (14966802805575, 14966802805578), (15217640136749, 15217640136752), (15469708590881, 15469708590884),
  (15722999955157, 15722999955160), (15977506164489, 15977506164492), (16233219297218, 16233219297221), (16490131570998, 16490131571001),
  (16748235338835, 16748235338838), (17007523085287, 17007523085290), (17267987422805, 17267987422808), (17529621088217, 17529621088220),
  (17792416939346, 17792416939349), (18056367951745, 18056367951748), (18321467215570, 18321467215573), (18587707932549, 18587707932552),
  (18855083413074, 18855083413077), (19123587073388, 19123587073391), (19393212432883, 19393212432886), (19663953111480, 19663953111483),
  (19935802827110, 19935802827113), (20208755393277, 20208755393280), (20482804716708, 20482804716711), (20757944795076, 20757944795079),
  (21034169714808, 21034169714811), (21311473648960, 21311473648963), (21589850855161, 21589850855164), (21869295673630, 21869295673633),
  (22149802525249, 22149802525252), (22431365909706, 22431365909709), (22713980403692, 22713980403695), (22997640659153, 22997640659156),
  (23282341401604, 23282341401607), (23568077428485, 23568077428488), (23854843607577, 23854843607580), (24142634875459, 24142634875462),
  (24431446236017, 24431446236020), (24721272758990, 24721272758993), (25012109578571, 25012109578574), (25303951892036, 25303951892039),
  (25596794958422, 25596794958425), (25890634097239, 25890634097242), (26185464687222, 26185464687225), (26481282165114, 26481282165117),
  (26778082024488, 26778082024491)
]

def supportGridAdverse375BLower330B1Span1N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower330B1Span1N64[i.val]!⟩

theorem supportGridValidAdverse375BLower330B1Span1N64 : supportGridAdverse375BLower330B1Span1N64.Valid (27/19:ℚ) (27/19:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (67/20 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2298713939301/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1582397958219/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12298713939301/10000000000000 : ℝ) ^ (67/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12298713939301/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(67/20:ℚ)) ⟨12298713939301, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (173513898719/125000000000 : ℝ) ^ (67/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(173513898719/125000000000:ℚ)) (y:=(3:ℚ)) (p:=(67/20:ℚ)) ⟨173513898719, 125000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (67/20 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(7609/6250:ℚ),(273273/125000:ℚ),(720403/1000000:ℚ),(2298713939301/10000000000000:ℚ),(1582397958219/10000000000000:ℚ)⟩
private def cap_adv330B1Span1p5_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(572301/50000000:ℚ),(572301/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p5_0_0_valid : cap_adv330B1Span1p5_0_0.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p5_0_0) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p5_0_1 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1954803942359/2000000000000:ℚ),(5091907/50000000:ℚ),(568489/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p5_0_1_valid : cap_adv330B1Span1p5_0_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p5_0_1) (p:=(67/20:ℚ)) (caps:=![⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p5_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9774019704807/10000000000000:ℚ),(1125603/20000000:ℚ),(5091907/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p5_0_2_valid : cap_adv330B1Span1p5_0_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p5_0_2) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p5_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(354013/6250000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p5_0_3_valid : cap_adv330B1Span1p5_0_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p5_0_3) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p5_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(354013/6250000:ℚ),(572301/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p5_0_4_valid : cap_adv330B1Span1p5_0_4.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p5_0_4) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p5_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(40310071/100000000:ℚ),(83119/1562500:ℚ)⟩⟩

private theorem cap_adv330B1Span1p5_0_5_valid : cap_adv330B1Span1p5_0_5.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p5_0_5) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p5_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p5_0_6_valid : cap_adv330B1Span1p5_0_6.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p5_0_6) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p5_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(10962581/50000000:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p5_0_7_valid : cap_adv330B1Span1p5_0_7.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p5_0_7) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p5_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p5_0_8_valid : cap_adv330B1Span1p5_0_8.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p5_0_8) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B1Span1p5_0 : ChartReplay 64 115 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span1N64 (by decide) (27/19:ℚ) 2386488864669600736607976887135552283043106509659930547601852405886176929054394415573267962318924483112718030106353615364695300837095971880891341743965221317426459960302307469886244678027390597192855400821242135408997755024571161059885625237801136018988422936575779113175390443861521477736457310707088436649198382255773139288576431914184438471966249424737535784829066432790936445540090886573495435815899534859367775108848887436486319337209218005854365638752407144920659991585547138727981528412720185949429087965825298298085297431585600897775391772573620205264554656098799030093080385625016539683779319660827701555018022942055489009057186234471126414445611040885521727836603896360846790144071702353637167968810951670134170084026688963163125093563716760316751064481181324644020460848132095916590548175310250136722624874110582002403115688108988064699458492103225265156327049570244121551229859959522006229744021447156051013299829702278157245923069472073718701009182850009055346063515299134001003983075511405476585421588932680988680214621095046288896859737694802765912310971833246776643828386669182669996942942216187333653290400236378053188905566510735836531183801826808841749044453170741524539336048722207134845967840087446672027559595815605627618377642669336309520299185221533273056274880362538490269046815049469330331156517624888643187418282359002524125291131279158847238963745198714916804816564890150081055927451662092651510835138306949482573113769481910144808380208771870570109377231432468815118842950441310519771667644814833541587352701026360001698213885472582868714187100527531890451671705370400878822240358173618714056281642199589580409072606541565953634685032623229723326500238716943458385143114354809842711547241860633718076067992255036055634002063848189366750620932701537473482371451841586818466789314629519255204761902590088964397390264150753353983615258326105617698603700071217298865309671372874824294382883979640497622852828126454990548703547869904373619662162490788350560519515482322573598193319884893096303638909433712657228806955488939112957557164522447761391461320636544982154526116966233537608849949109223290451747726498094935221785518521784187388545030612327071607000679657876819821586860900735565473927309179587669615018154330567553001525681665214158089848494456284079691636612897786901915563088300290428143273860285445765880416073170648398693486933508627412168301903569057060343167899828019711887885863235087055665572479707000738765951824498072393062152987787215586386599815850906559254928126204901440983990255810005744880016336649649354851987233451009508603884683125126570279518227936733553017936015010223121835325708179672982332739569503017880432997553045732572322803137129908004478396261372401957017835598242809302419135674341648326653566080735784953177238843029228730998346022619202671409127892824500742668045664063221936347439149241550632396390309936774574667206803365910443868657184751366021312290231738550030238703175636645953777195228560429919659427639 j.val
  caps := ![cap_adv330B1Span1p5_0_0,cap_adv330B1Span1p5_0_1,cap_adv330B1Span1p5_0_2,cap_adv330B1Span1p5_0_3,cap_adv330B1Span1p5_0_4,cap_adv330B1Span1p5_0_5,cap_adv330B1Span1p5_0_6,cap_adv330B1Span1p5_0_7,cap_adv330B1Span1p5_0_8]
  extra := asRow 0 0

private def leaf_adv330B1Span1p5_0_0 : ReplayLeaf 115 9 := (decodeReplayLeaf 16 3736619167641067003107438385879844583261958608164650652728098495154017958814646527163631343757638105331959355747427987166386900938365970694521612734436463718405294878349713357025857441608443696999288119987430883669003848686630927274097224907858050 (-43037153303064441/10000000000000000:ℚ) true)
private def leaf_adv330B1Span1p5_0_1 : ReplayLeaf 115 9 := (decodeReplayLeaf 16 3699107314759371406166310258025902126813049865089251762265830133277370086935951727807264457980093389269745270039248582363086224923691454724555610856642342621282460082575027702507646776135648649164547624124645988173091530993243656562425266432303234 (-266281897115474889/62500000000000000:ℚ) true)
private def leaf_adv330B1Span1p5_0_2 : ReplayLeaf 115 9 := (decodeReplayLeaf 16 3642050183181405146363924898385793402286360404628324670899845150196532969338387791211981910374349152925862452764364121589436998617922799898730259164878281464331204530170300896780032740613144526266233522237739160289401557421233098965172451079483522 (-1048698500119741389/250000000000000000:ℚ) true)
private def leaf_adv330B1Span1p5_0_3 : ReplayLeaf 115 9 := (decodeReplayLeaf 16 3727497141568367388820279196523773339789924446185546355229564632056647183329410825644057972665385832342378547563567939492614982581622802761697688133307216641715336542517847976611183432146973476199777566204488632918206102941459446984836579524927616 (-536651109876860373/125000000000000000:ℚ) true)
private def leaf_adv330B1Span1p5_0_4 : ReplayLeaf 115 9 := (decodeReplayLeaf 16 3729754108172309135146738762241174452230314118072511078144091210862559045599972370460869889709308183155187276571431678691426666959018629292989467165610092378176799324779451529292078294808760678548303848552428421700188290578240153329454341171929218 (-1073952099569939487/250000000000000000:ℚ) true)
private def leaf_adv330B1Span1p5_0_5 : ReplayLeaf 115 9 := (decodeReplayLeaf 16 3721542161881972106347462527070617575739996820465367911886748538949468413110682031643000713728671463851471849857220297399641803028107652083636763334946806004420497170480797673727364106804628925350117828823850779022737211715618768732642638385946754 (-21431750304956523/5000000000000000:ℚ) true)
private def leaf_adv330B1Span1p5_0_6 : ReplayLeaf 115 9 := (decodeReplayLeaf 16 3643843384172154282977218110149347485913644897137217948865184889849114706684440908189609460600721242987583407098424429782508345256965870505629310889665466619120306321862481229016524620087033149444416469053175675401027019939037109404858824683040898 (-52460741088957597/12500000000000000:ℚ) true)
private def leaf_adv330B1Span1p5_0_7 : ReplayLeaf 115 9 := (decodeReplayLeaf 16 3710229198176376265886527210267792319864772988223875594793188150461093289592442471642709194884387860471725653005774586894087080942162133436735708252617868260432265518303400945731850075165170677850396872089803689925116820213561888648723522433953922 (-267082516606204071/62500000000000000:ℚ) true)
private def leaf_adv330B1Span1p5_0_8 : ReplayLeaf 115 9 := (decodeReplayLeaf 16 3622280197608132526517535034669812021307307797726467113863885683939181736900366087556974102173774027912556978614880371800848677896599724157767241447669552449853269584773415784337915769759655446062410424348666340357191455477046021455802380298240130 (-52150294059636531/12500000000000000:ℚ) true)
private def leaf_adv330B1Span1p5_0_9 : ReplayLeaf 115 9 := (decodeReplayLeaf 16 3696443156477191147910075678184623606541239885383514293271987066736560732552455710153254557951222962222485395773696803816267522611996525841601498113385788537651985485276513763478026311188290593026782235809519276436269028107987080596996434840092802 (-212872099170932409/50000000000000000:ℚ) true)
private def leaf_adv330B1Span1p5_0_10 : ReplayLeaf 115 9 := (decodeReplayLeaf 16 3356065191230993436126502482738983543295846634018329963555712702471030713409590839664726036152278220881102953757185131051569801472017325980435723466050703761780829784703654865166764247458959299170340421346386231452392859085363813737675396495528066 (-263407648306044429/62500000000000000:ℚ) true)
private def leaf_adv330B1Span1p5_0_11 : ReplayLeaf 115 9 := (decodeReplayLeaf 16 3682988900589904804608497411235426369187315724000762905563391648980869914771736806434558277032967481279586373556784709896874999863299708730098910134841974877362744963449385190534167309721358555209344592321854895571785130076755610837402930525991042 (-530243224758652461/125000000000000000:ℚ) true)
private def leaf_adv330B1Span1p5_0_12 : ReplayLeaf 115 9 := (decodeReplayLeaf 16 3729500020356712555857276200556655814282988095800213573561370008384278760002366872415286318813326648859327874964174006219007680241570193685531759045097798251386013039865707481586092574917751694287726747446945832830528516434846232277265690958962818 (-33558717044201589/7812500000000000:ℚ) true)
private def leaf_adv330B1Span1p5_0_13 : ReplayLeaf 115 9 := (decodeReplayLeaf 16 3628438890344838652364791566366196294172882874494630909293147187632121215137526132988765935374347977341716371709348107646033914355882289147042450417666151886918922925393052195291969753170348936678536652660188816006671010445753922663447828815696002 (-214903705240233279/50000000000000000:ℚ) true)
private def leaf_adv330B1Span1p5_0_14 : ReplayLeaf 115 9 := (decodeReplayLeaf 16 3173017750228958636010404696308467221875088592438354354635611075369179393134548836118917948650297789900146557473219018248634134673600347740551601107709774826086722446622823037496191614592525982379527989122164205211014586286929726737790704258519170 (-1057992395861159127/250000000000000000:ℚ) true)
private def leaf_adv330B1Span1p5_0_15 : ReplayLeaf 115 9 := (decodeReplayLeaf 16 2999257446797631658364872610402869700044940461070578292368381308747077573729265987424435207278072577817625353900342285491257668546165850386917402520939302726502995564343589708805610007219421212494685213366772252950778166372860168415173292592021634 (-1053894983349883179/250000000000000000:ℚ) true)
private def leaf_adv330B1Span1p5_0_16 : ReplayLeaf 115 9 := (decodeReplayLeaf 16 3729762443190350314734448867816190941689599156878662957450428782739603570523387140238381595587784981191228847460046327702162911901046006165109862682561100031294075482203674410579885609185116625936400813140167095611624088897036583229933447362039938 (-107395447918252329/25000000000000000:ℚ) true)
private def leaf_adv330B1Span1p5_0_17 : ReplayLeaf 115 9 := (decodeReplayLeaf 16 3703545164880697992721394224123238469529873846960500105708408634004964660286517274490301794100965189943403198355942895078938870578852247133657349814679794264349506291338185012152993484032049234673880879628435713899625056034551070147357775894581378 (-533202718029851901/125000000000000000:ℚ) true)
private def leaf_adv330B1Span1p5_0_18 : ReplayLeaf 115 9 := (decodeReplayLeaf 16 3680714222072625521589624246283361510017002109569125827241706562927015598521345795440937490886315292861899426245525822997638752058453649409687218255885052859041482996697627615499455715761765615888593563502571749392582811475569057151719655296684162 (-529915731266743683/125000000000000000:ℚ) true)
private def leaf_adv330B1Span1p5_0_19 : ReplayLeaf 115 9 := (decodeReplayLeaf 16 3582174356877390099367077446066488056278349454287478644594609710533877232294236617933815141912022816829623658845035623092551679088534623151984844594482605050814109540532375766118633091193189503966687304493604802326518733294559461052129250301845634 (-515728857554261397/125000000000000000:ℚ) true)

private def tree_adv330B1Span1p5_0 : ChartTree 115 9 :=
  .split 1 true
    (.split 0 true
      (.split 0 false
        (.split 2 true
          (.split 1 false
            (.split 2 false
              (.split 1 true
                (.split 0 true
                  (.split 1 false
                    (.split 0 false
                      (.split 2 true
                        (.split 2 false
                          (.leaf leaf_adv330B1Span1p5_0_0)
                          (.leaf leaf_adv330B1Span1p5_0_1))
                        (.leaf leaf_adv330B1Span1p5_0_2))
                      (.leaf leaf_adv330B1Span1p5_0_3))
                    (.split 0 false
                      (.leaf leaf_adv330B1Span1p5_0_4)
                      (.leaf leaf_adv330B1Span1p5_0_5)))
                  (.leaf leaf_adv330B1Span1p5_0_6))
                (.leaf leaf_adv330B1Span1p5_0_7))
              (.leaf leaf_adv330B1Span1p5_0_8))
            (.split 2 false
              (.leaf leaf_adv330B1Span1p5_0_9)
              (.leaf leaf_adv330B1Span1p5_0_10)))
          (.leaf leaf_adv330B1Span1p5_0_11))
        (.split 1 false
          (.leaf leaf_adv330B1Span1p5_0_12)
          (.split 2 true
            (.split 2 false
              (.leaf leaf_adv330B1Span1p5_0_13)
              (.leaf leaf_adv330B1Span1p5_0_14))
            (.leaf leaf_adv330B1Span1p5_0_15))))
      (.leaf leaf_adv330B1Span1p5_0_16))
    (.split 0 true
      (.split 0 false
        (.leaf leaf_adv330B1Span1p5_0_17)
        (.leaf leaf_adv330B1Span1p5_0_18))
      (.leaf leaf_adv330B1Span1p5_0_19))

private theorem support_adv330B1Span1p5_0 : ∀ j, ((model_adv330B1Span1p5_0.support j).witness).Valid supportGridAdverse375BLower330B1Span1N64 (27/19:ℚ) := by
  decide +kernel

private theorem leaf_adv330B1Span1p5_0_0_valid : leaf_adv330B1Span1p5_0_0.Valid model_adv330B1Span1p5_0 (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p5_0) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false) leaf_adv330B1Span1p5_0_0 (by decide +kernel)
private theorem leaf_adv330B1Span1p5_0_1_valid : leaf_adv330B1Span1p5_0_1.Valid model_adv330B1Span1p5_0 (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p5_0) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false true) leaf_adv330B1Span1p5_0_1 (by decide +kernel)
private theorem leaf_adv330B1Span1p5_0_2_valid : leaf_adv330B1Span1p5_0_2.Valid model_adv330B1Span1p5_0 ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p5_0) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_adv330B1Span1p5_0_2 (by decide +kernel)
private theorem leaf_adv330B1Span1p5_0_3_valid : leaf_adv330B1Span1p5_0_3.Valid model_adv330B1Span1p5_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p5_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv330B1Span1p5_0_3 (by decide +kernel)
private theorem leaf_adv330B1Span1p5_0_4_valid : leaf_adv330B1Span1p5_0_4.Valid model_adv330B1Span1p5_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p5_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv330B1Span1p5_0_4 (by decide +kernel)
private theorem leaf_adv330B1Span1p5_0_5_valid : leaf_adv330B1Span1p5_0_5.Valid model_adv330B1Span1p5_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p5_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv330B1Span1p5_0_5 (by decide +kernel)
private theorem leaf_adv330B1Span1p5_0_6_valid : leaf_adv330B1Span1p5_0_6.Valid model_adv330B1Span1p5_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p5_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_adv330B1Span1p5_0_6 (by decide +kernel)
private theorem leaf_adv330B1Span1p5_0_7_valid : leaf_adv330B1Span1p5_0_7.Valid model_adv330B1Span1p5_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p5_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_adv330B1Span1p5_0_7 (by decide +kernel)
private theorem leaf_adv330B1Span1p5_0_8_valid : leaf_adv330B1Span1p5_0_8.Valid model_adv330B1Span1p5_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p5_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv330B1Span1p5_0_8 (by decide +kernel)
private theorem leaf_adv330B1Span1p5_0_9_valid : leaf_adv330B1Span1p5_0_9.Valid model_adv330B1Span1p5_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p5_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false false) leaf_adv330B1Span1p5_0_9 (by decide +kernel)
private theorem leaf_adv330B1Span1p5_0_10_valid : leaf_adv330B1Span1p5_0_10.Valid model_adv330B1Span1p5_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p5_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_adv330B1Span1p5_0_10 (by decide +kernel)
private theorem leaf_adv330B1Span1p5_0_11_valid : leaf_adv330B1Span1p5_0_11.Valid model_adv330B1Span1p5_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p5_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true true) leaf_adv330B1Span1p5_0_11 (by decide +kernel)
private theorem leaf_adv330B1Span1p5_0_12_valid : leaf_adv330B1Span1p5_0_12.Valid model_adv330B1Span1p5_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p5_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) leaf_adv330B1Span1p5_0_12 (by decide +kernel)
private theorem leaf_adv330B1Span1p5_0_13_valid : leaf_adv330B1Span1p5_0_13.Valid model_adv330B1Span1p5_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p5_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false) leaf_adv330B1Span1p5_0_13 (by decide +kernel)
private theorem leaf_adv330B1Span1p5_0_14_valid : leaf_adv330B1Span1p5_0_14.Valid model_adv330B1Span1p5_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p5_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) leaf_adv330B1Span1p5_0_14 (by decide +kernel)
private theorem leaf_adv330B1Span1p5_0_15_valid : leaf_adv330B1Span1p5_0_15.Valid model_adv330B1Span1p5_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p5_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) leaf_adv330B1Span1p5_0_15 (by decide +kernel)
private theorem leaf_adv330B1Span1p5_0_16_valid : leaf_adv330B1Span1p5_0_16.Valid model_adv330B1Span1p5_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p5_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) leaf_adv330B1Span1p5_0_16 (by decide +kernel)
private theorem leaf_adv330B1Span1p5_0_17_valid : leaf_adv330B1Span1p5_0_17.Valid model_adv330B1Span1p5_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p5_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false false) leaf_adv330B1Span1p5_0_17 (by decide +kernel)
private theorem leaf_adv330B1Span1p5_0_18_valid : leaf_adv330B1Span1p5_0_18.Valid model_adv330B1Span1p5_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p5_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true) leaf_adv330B1Span1p5_0_18 (by decide +kernel)
private theorem leaf_adv330B1Span1p5_0_19_valid : leaf_adv330B1Span1p5_0_19.Valid model_adv330B1Span1p5_0 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p5_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) leaf_adv330B1Span1p5_0_19 (by decide +kernel)

private theorem valid_adv330B1Span1p5_0 : tree_adv330B1Span1p5_0.Valid model_adv330B1Span1p5_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv330B1Span1p5_0_0_valid,leaf_adv330B1Span1p5_0_1_valid⟩,leaf_adv330B1Span1p5_0_2_valid⟩,leaf_adv330B1Span1p5_0_3_valid⟩,⟨leaf_adv330B1Span1p5_0_4_valid,leaf_adv330B1Span1p5_0_5_valid⟩⟩,leaf_adv330B1Span1p5_0_6_valid⟩,leaf_adv330B1Span1p5_0_7_valid⟩,leaf_adv330B1Span1p5_0_8_valid⟩,⟨leaf_adv330B1Span1p5_0_9_valid,leaf_adv330B1Span1p5_0_10_valid⟩⟩,leaf_adv330B1Span1p5_0_11_valid⟩,⟨leaf_adv330B1Span1p5_0_12_valid,⟨⟨leaf_adv330B1Span1p5_0_13_valid,leaf_adv330B1Span1p5_0_14_valid⟩,leaf_adv330B1Span1p5_0_15_valid⟩⟩⟩,leaf_adv330B1Span1p5_0_16_valid⟩,⟨⟨leaf_adv330B1Span1p5_0_17_valid,leaf_adv330B1Span1p5_0_18_valid⟩,leaf_adv330B1Span1p5_0_19_valid⟩⟩

theorem middlePrimal_replay_adv330B1Span1p5_0 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(27/8 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B1Span1p5_0.orders model_adv330B1Span1p5_0.signs := by
    simpa only [model_adv330B1Span1p5_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B1Span1p5_0.orders model_adv330B1Span1p5_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B1Span1p5_0.orders model_adv330B1Span1p5_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B1Span1p5_0.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B1Span1p5_0_0_valid
    · exact cap_adv330B1Span1p5_0_1_valid
    · exact cap_adv330B1Span1p5_0_2_valid
    · exact cap_adv330B1Span1p5_0_3_valid
    · exact cap_adv330B1Span1p5_0_4_valid
    · exact cap_adv330B1Span1p5_0_5_valid
    · exact cap_adv330B1Span1p5_0_6_valid
    · exact cap_adv330B1Span1p5_0_7_valid
    · exact cap_adv330B1Span1p5_0_8_valid
  have hExtra : model_adv330B1Span1p5_0.extra.eval (chartPoint p X)≤model_adv330B1Span1p5_0.extra.bound := by
    simp only [model_adv330B1Span1p5_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B1Span1p5_0.signs i (model_adv330B1Span1p5_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B1Span1p5_0 p (67/20 : ℝ) (27/8:ℚ) (27/19:ℚ) supportGridAdverse375BLower330B1Span1N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span1N64,support_adv330B1Span1p5_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B1Span1p5_0 valid_adv330B1Span1p5_0
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (67/20 : ℝ)≤p) (hb : p≤(27/8 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,false,false]]]
    OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B1Span1p5_0 p ha hb X h

#print axioms solution
