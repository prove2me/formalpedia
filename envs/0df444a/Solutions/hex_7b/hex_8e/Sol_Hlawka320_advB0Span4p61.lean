-- Prove2me | solution 1 for Hlawka320.advB0Span4p61
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T13:21:01.435167+00:00
-- url     : https://prove2.me/submissions/7f66d683-4b55-4e55-813a-061e3ed15a6c

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower320B0Span4N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10227267658717, 10227267658720), (10456112238340, 10456112238343), (10686520538523, 10686520538526),
  (10918479665483, 10918479665486), (11151977020449, 11151977020452), (11387000288730, 11387000288733), (11623537429321, 11623537429324),
  (11861576665044, 11861576665047), (12101106473168, 12101106473171), (12342115576493, 12342115576496), (12584592934857, 12584592934860),
  (12828527737053, 12828527737056), (13073909393121, 13073909393124), (13320727526993, 13320727526996), (13568971969483, 13568971969486),
  (13818632751585, 13818632751588), (14069700098074, 14069700098077), (14322164421383, 14322164421386), (14576016315754, 14576016315757),
  (14831246551631, 14831246551634), (15087846070298, 15087846070301), (15345805978736, 15345805978739), (15605117544699, 15605117544702),
  (15865772191983, 15865772191986), (16127761495897, 16127761495900), (16391077178904, 16391077178907), (16655711106445, 16655711106448),
  (16921655282918, 16921655282921), (17188901847814, 17188901847817), (17457443072011, 17457443072014), (17727271354189, 17727271354192),
  (17998379217400, 17998379217403), (18270759305749, 18270759305752), (18544404381207, 18544404381210), (18819307320536, 18819307320539),
  (19095461112321, 19095461112324), (19372858854117, 19372858854120), (19651493749685, 19651493749688), (19931359106336, 19931359106339),
  (20212448332355, 20212448332358), (20494754934524, 20494754934527), (20778272515721, 20778272515724), (21062994772605, 21062994772608),
  (21348915493376, 21348915493379), (21636028555603, 21636028555606), (21924327924136, 21924327924139), (22213807649073, 22213807649076),
  (22504461863799, 22504461863802), (22796284783084, 22796284783087), (23089270701245, 23089270701248), (23383413990359, 23383413990362),
  (23678709098538, 23678709098541), (23975150548250, 23975150548253), (24272732934702, 24272732934705), (24571450924255, 24571450924258),
  (24871299252905, 24871299252908), (25172272724793, 25172272724796), (25474366210772, 25474366210775), (25777574647005, 25777574647008),
  (26081893033608, 26081893033611), (26387316433338, 26387316433341), (26693839970305, 26693839970308), (27001458828732, 27001458828735),
  (27310168251745, 27310168251748)
]

def supportGridAdverse375BLower320B0Span4N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower320B0Span4N64[i.val]!⟩

theorem supportGridValidAdverse375BLower320B0Span4N64 : supportGridAdverse375BLower320B0Span4N64.Valid (129/89:ℚ) (129/89:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (16/5 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (75580566273/312500000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1677567971093/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (388080566273/312500000000 : ℝ) ^ (16/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(388080566273/312500000000:ℚ)) (y:=(2:ℚ)) (p:=(16/5:ℚ)) ⟨388080566273, 312500000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (14096146091829/10000000000000 : ℝ) ^ (16/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14096146091829/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(16/5:ℚ)) ⟨14096146091829, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (16/5 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(58151/50000:ℚ),(2309949/1000000:ℚ),(709413/1000000:ℚ),(75580566273/312500000000:ℚ),(1677567971093/10000000000000:ℚ)⟩
private def cap_adv320B0Span4p61_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p61_0_0_valid : cap_adv320B0Span4p61_0_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p61_0_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p61_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(3066149/50000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p61_0_1_valid : cap_adv320B0Span4p61_0_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p61_0_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p61_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p61_0_2_valid : cap_adv320B0Span4p61_0_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p61_0_2) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p61_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(10452569/25000000:ℚ),(3066149/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p61_0_3_valid : cap_adv320B0Span4p61_0_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p61_0_3) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p61_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(831530256883/1250000000000:ℚ),(9956093/25000000:ℚ),(9956093/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p61_0_4_valid : cap_adv320B0Span4p61_0_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p61_0_4) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p61_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(10452569/25000000:ℚ),(4595667/20000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p61_0_5_valid : cap_adv320B0Span4p61_0_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p61_0_5) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p61_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(24185781/100000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p61_0_6_valid : cap_adv320B0Span4p61_0_6.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p61_0_6) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p61_0_7 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(897194994383/1250000000000:ℚ),(14659007/50000000:ℚ),(9956093/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p61_0_7_valid : cap_adv320B0Span4p61_0_7.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p61_0_7) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p61_0_8 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(581670991047/1000000000000:ℚ),(50330731/100000000:ℚ),(35522297/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p61_0_8_valid : cap_adv320B0Span4p61_0_8.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p61_0_8) (p:=(16/5:ℚ)) (caps:=![⟨(995717297069/2500000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span4p61_0 : ChartReplay 64 97 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span4N64 (by decide) (129/89:ℚ) 820309965356958624444247570044648746420335185961014774983565127697739767645469378531448862354533587308832375768793587156122588380093465873999529681278316400775344700100337790082478138590398155739479634361607808830097158992235067563461324814991471807825639492296607101772585139775173675750390386288182821635707593002426714368248401142917003845198024687635296143392753426399945960806484319301369750894400980180276878017932214617059294375123461546791240552905583952786964392842388961742752313249688742869717162130295455870321841705353319774600396666982186995005517602606561184840830303791653738258012034978815330176071320471733757790172272376013386858372195895933971642294289266237455959857887349901808438092441740958422865355487214666186087572194605637185088352978016465796821915855298713050995741589743894706198451062336030575935353436033602180514068252954246978686732592456260900291048008588981654682417531308794397689950925405366190157072258729309817310474510810721480265367079724725042869551653523679690953929408637415099477855524279479682106649098488045567652242146818689838873591645454945584476623933692628070388624293247820093007066606254470638741042382954358158518013790325842096247465457220951663327532914551170291745115588235291790505624543414503899615211326962393770930339604450650523331808761201952808502504748891256869824095237797266694422698865747142464859367013859063516088336618306409909324164710187359998612735136254937601819145551633379203477828235392913828564337853982956024898011898183382440882309723663994935146156994454056292663814052061594686242471152504821950257983799757379917384672868514975438141912779441584593241578611872198671082834733669110171799652393038447061720032524589995144099243585778955314468004025446476542869195761760278308993040716516283142942023145422263003046155649272359879138317446221823141616761246753582207547004059279851313396958917275350434005846325805065414021986040521601416744509945615166811925661915657052846198830946827010473144121622412645626443798620899034623775898055031465353914858111080449364510018643288294159926767141077884924214740933013600001186491755214941126468913932271370815076593635543035553071690793608119210981261761608958328510054468023027556243032757276916977987412759457682080699195739043223637119516403975413346170241024240890950060493723920102436863576026816254579879736449775316512137727588158671624565775952913722622394181904509611053061701558732959573559822086205534649453909687954406799114707770869267363690895406789209494665883006712 j.val
  caps := ![cap_adv320B0Span4p61_0_0,cap_adv320B0Span4p61_0_1,cap_adv320B0Span4p61_0_2,cap_adv320B0Span4p61_0_3,cap_adv320B0Span4p61_0_4,cap_adv320B0Span4p61_0_5,cap_adv320B0Span4p61_0_6,cap_adv320B0Span4p61_0_7,cap_adv320B0Span4p61_0_8]
  extra := asRow 0 0

private def leaf_adv320B0Span4p61_0_0 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 3451028187621616934818206779577555806580000142010570188125213206851293387755003357812233664176289913823816130266426060241267423538648203571183494674538810233890866883428510374666929939004290020986061735973181029785518360414924450510368196877049986 (-496847631354481203/125000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_0_1 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 3288937690855770620016122423015489442083650099661250065279019395759562100400184764784468456590687160095183147658214905836109717936431790949747900013587741068473841600883945744941304482398933844476947665336894920888556731576014343326608141222347008 (-3788090486294361/1000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_0_2 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 3386166457713140827860702330011531039910202639556982940787039860599894774434366252012406000935493544642701206336902149616456064344500524086363928892066169785833500987906576999575496383972763663690861990030900373757955866752914268752511993548689537 (-39000753791340963/10000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_0_3 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 3435315246032917605135075052824482162033120812988512762788728029549810591067390871796477111359183048998133816101100718371970956070208078159971299524868965179896226182363381027641586515985535464283270390842789376259098359585933581571914215289606273 (-9891708233014263/2500000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_0_4 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 3401016099808233581446298783678362119860845985738524195538590790142098645966070030333814090605480691517265665518966518784503307706846304620590806827555496816085378847189336770644196892282755972220287814909637432038963806979931418030347427531915522 (-979294678116380331/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_0_5 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 2572951722858156704077208473300918522391996320086305076268737847896484778442769829928949745083970264653415030309701005420368381901702388031078595762234201727433068764184474324204154546269589252514856794156236480607160269014220235219624101948600449 (-497002661314177606791/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_0_6 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 2898664796893529409191085185165511147578758074618717790414686546904990692508915885354543345428190544687824112717651660596880471478068497202368980233027286981696717128453753661509487409504950161462453949575657865975049607697891633001818977501536385 (-992930345377967141619/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_0_7 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 3398909371904482471873798190984987510750763637801045514050204772444124861994512795388211605430329710064923789863890963910292823809155600782438701939164390352873387998596961904238378912582146078779061015320970069594003437524301926093004278182998147 (-978688073293592697/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_0_8 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 3298161664617884934443998970665267931640287048732028781164844359130635925937639639022867780213515664403126405471151718135033850916014907863793309481798519049977002658224033656657916802680162107655075749087744092759566731715131696422697913545633923 (-237419644666807143/62500000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_0_9 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 2948158134021580258243204654834674192790272461885840742797938792034979593736627214639509630580110922561368327189256816874109042277043066627195113752836400033304824866334668828794827952950610525488037175929841218345881773575805699909266648426524932 (-122719481560743766983/31250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_0_10 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 2936844232626454145339301988162458655088626550090732966483117364760002631233051496788286298981676193620592564200723949569208709694793213507870237392770751303600157877373741728312022571722970763222258614027694322744548578974639352346094552515887364 (-489293028956395788903/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_0_11 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 1875013126627103737707315912484824049856466820337664512542621138826555188846391126011551571207330147723003252357296368412885256305413068695250811673817534704864862359394352866368043610095940785321663765153492556475715804861427676623248153032347908 (-39714081248588763/10000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_0_12 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 3362309135574100950287772330234627886947724255513015496458593619919651510941657527847722371563620831992726033032014296065221872097536063208334316749197305471674498077515245706841960289757554457927122755037287686546805665059701381789976626760831107 (-1936298654350583387649/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_0_13 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 2800690124062274310108522854131063710739277235479967467365369078872740281518759030571599079200148747440405492975658891681315860593465235529861298604891097822210844260051339207746865576203948187315584006261698973461770692063403271954707956495392899 (-49405079830489146339/12500000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_0_14 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 2793102105966177282569627672146853302629268289449418598480150866294555368224149482899983492861670844286904574581126479256431416107574421357007267218708464553940242419102601329171062159405429306592344953860187914413663189361259375841109325869723908 (-1966456143394247597331/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_0_15 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 2112230318723010765184467034004201783553336702618828289159597408712014283113974328216546626241795116364006769341389916379772223448881513969415850734073909223296729164304422569748349312796224739184490163963678142144002600739733298585946550946041985 (-493320266670138066117/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_0_16 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 1629373815551566793014001491972871170766413887968898924413176314310233476241254041830492003179811966724314882534593392910594784423647868024386499221883186347135800516209457220083859120115569179665840713469959273778204943655028712698029389435928840 (-1236407708906427/312500000000000:ℚ) true)
private def leaf_adv320B0Span4p61_0_17 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 2580709619040705478347928564803934786726505554704628214835484804027761317624487096513637033029830389505793185133003132308638680243353117087199844933061338905226101522553902883069418622840183206594238732886299872322476429327079542789983838495752452 (-97574841861139995153/25000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_0_18 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 1555792250237806902100718450639239069655315926492128949308587300956949967090350192448069471168609233427370260732430356589808845037438294471832658804497938444921761651789219228541184383568596104948120866016899695803943266702687861646533390198681729 (-19655669226097117671/5000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_0_19 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 1413675243720092324956858524716232185295374040438568521269100407600352115965159988972337274942585242213477559357210224345408711733710579745948789357164052676370702792560528566227080672469039741826268694492401217356129310394769119726385668776861960 (-986418736891907233497/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_0_20 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 2738288657057148979275649030892461915727696465824638332197099801105457087601328096299497747264560755714767585217989525002964375710198791023752094523026660575767912180557267087951135970802839922886775340086180714673816937699680650172365986038472842 (-1947975732150574703577/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_0_21 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 3347002187504797668770449580664288491747943640065454109429218045572861763526609463485061215564167341468000166791089547918166147328519015021540949034088749139440370513096477842188303717666427226629751560642923299202807188783270324729657853542289537 (-481870907174780643/125000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_0_22 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 3227041378037798554293416729579560831061171982876026328118145166825986738343304833979026873458658692512279390287491827795790187348660298228231658414599531935180954980153814539587185163786658416123165040364347612964610035542540601318827514759331971 (-116150014364021955027/31250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_0_23 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 1318944429675777275553727971776568983670569675665761110044547734601185340535518319844305224425981787619268141823184905398978455282377457593705476573207894261841261092690084348112649753791287354117059769705201581497401692090093984189455148172132612 (-248574103966180691877/62500000000000000000:ℚ) true)

private def tree_adv320B0Span4p61_0 : ChartTree 97 9 :=
  .split 2 true
    (.split 0 false
      (.split 1 false
        (.split 2 false
          (.split 0 true
            (.split 1 true
              (.leaf leaf_adv320B0Span4p61_0_0)
              (.leaf leaf_adv320B0Span4p61_0_1))
            (.leaf leaf_adv320B0Span4p61_0_2))
          (.leaf leaf_adv320B0Span4p61_0_3))
        (.split 2 false
          (.split 1 true
            (.leaf leaf_adv320B0Span4p61_0_4)
            (.leaf leaf_adv320B0Span4p61_0_5))
          (.leaf leaf_adv320B0Span4p61_0_6)))
      (.split 1 false
        (.split 0 true
          (.split 2 false
            (.leaf leaf_adv320B0Span4p61_0_7)
            (.leaf leaf_adv320B0Span4p61_0_8))
          (.split 2 false
            (.split 1 true
              (.leaf leaf_adv320B0Span4p61_0_9)
              (.leaf leaf_adv320B0Span4p61_0_10))
            (.leaf leaf_adv320B0Span4p61_0_11)))
        (.split 0 true
          (.split 1 true
            (.leaf leaf_adv320B0Span4p61_0_12)
            (.leaf leaf_adv320B0Span4p61_0_13))
          (.split 2 false
            (.split 1 true
              (.leaf leaf_adv320B0Span4p61_0_14)
              (.split 0 false
                (.leaf leaf_adv320B0Span4p61_0_15)
                (.leaf leaf_adv320B0Span4p61_0_16)))
            (.split 1 true
              (.leaf leaf_adv320B0Span4p61_0_17)
              (.split 0 false
                (.leaf leaf_adv320B0Span4p61_0_18)
                (.leaf leaf_adv320B0Span4p61_0_19)))))))
    (.split 2 false
      (.leaf leaf_adv320B0Span4p61_0_20)
      (.split 0 false
        (.leaf leaf_adv320B0Span4p61_0_21)
        (.split 0 true
          (.leaf leaf_adv320B0Span4p61_0_22)
          (.leaf leaf_adv320B0Span4p61_0_23))))

private def supportIndex_adv320B0Span4p61_0 {n : ℕ} (start : ℕ) (h : start+n≤97)
    (j : Fin n) : Fin 97 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_adv320B0Span4p61_0_through64 : ∀ j : Fin 64, ((model_adv320B0Span4p61_0.support (supportIndex_adv320B0Span4p61_0 0 (by decide) j)).witness).Valid supportGridAdverse375BLower320B0Span4N64 (129/89:ℚ) := by
  decide +kernel

private theorem support_adv320B0Span4p61_0_through97 : ∀ j : Fin 33, ((model_adv320B0Span4p61_0.support (supportIndex_adv320B0Span4p61_0 64 (by decide) j)).witness).Valid supportGridAdverse375BLower320B0Span4N64 (129/89:ℚ) := by
  decide +kernel

private theorem support_adv320B0Span4p61_0 : ∀ j, ((model_adv320B0Span4p61_0.support j).witness).Valid supportGridAdverse375BLower320B0Span4N64 (129/89:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_adv320B0Span4p61_0 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_adv320B0Span4p61_0_through64 a
    rwa [hEq] at hValid
  by_cases ht97 : j.val<97
  · let a : Fin 33 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_adv320B0Span4p61_0 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_adv320B0Span4p61_0_through97 a
    rwa [hEq] at hValid
  omega

private theorem leaf_adv320B0Span4p61_0_0_valid : leaf_adv320B0Span4p61_0_0.Valid model_adv320B0Span4p61_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false) leaf_adv320B0Span4p61_0_0 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_0_1_valid : leaf_adv320B0Span4p61_0_1.Valid model_adv320B0Span4p61_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) leaf_adv320B0Span4p61_0_1 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_0_2_valid : leaf_adv320B0Span4p61_0_2.Valid model_adv320B0Span4p61_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_adv320B0Span4p61_0_2 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_0_3_valid : leaf_adv320B0Span4p61_0_3.Valid model_adv320B0Span4p61_0 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_adv320B0Span4p61_0_3 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_0_4_valid : leaf_adv320B0Span4p61_0_4.Valid model_adv320B0Span4p61_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true false) leaf_adv320B0Span4p61_0_4 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_0_5_valid : leaf_adv320B0Span4p61_0_5.Valid model_adv320B0Span4p61_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true true) leaf_adv320B0Span4p61_0_5 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_0_6_valid : leaf_adv320B0Span4p61_0_6.Valid model_adv320B0Span4p61_0 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_adv320B0Span4p61_0_6 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_0_7_valid : leaf_adv320B0Span4p61_0_7.Valid model_adv320B0Span4p61_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false) leaf_adv320B0Span4p61_0_7 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_0_8_valid : leaf_adv320B0Span4p61_0_8.Valid model_adv320B0Span4p61_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true) leaf_adv320B0Span4p61_0_8 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_0_9_valid : leaf_adv320B0Span4p61_0_9.Valid model_adv320B0Span4p61_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true false) leaf_adv320B0Span4p61_0_9 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_0_10_valid : leaf_adv320B0Span4p61_0_10.Valid model_adv320B0Span4p61_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true true) leaf_adv320B0Span4p61_0_10 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_0_11_valid : leaf_adv320B0Span4p61_0_11.Valid model_adv320B0Span4p61_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false true) leaf_adv320B0Span4p61_0_11 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_0_12_valid : leaf_adv320B0Span4p61_0_12.Valid model_adv320B0Span4p61_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false) leaf_adv320B0Span4p61_0_12 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_0_13_valid : leaf_adv320B0Span4p61_0_13.Valid model_adv320B0Span4p61_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true) leaf_adv320B0Span4p61_0_13 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_0_14_valid : leaf_adv320B0Span4p61_0_14.Valid model_adv320B0Span4p61_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false).bisect 1 true false) leaf_adv320B0Span4p61_0_14 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_0_15_valid : leaf_adv320B0Span4p61_0_15.Valid model_adv320B0Span4p61_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false).bisect 1 true true).bisect 0 false false) leaf_adv320B0Span4p61_0_15 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_0_16_valid : leaf_adv320B0Span4p61_0_16.Valid model_adv320B0Span4p61_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false).bisect 1 true true).bisect 0 false true) leaf_adv320B0Span4p61_0_16 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_0_17_valid : leaf_adv320B0Span4p61_0_17.Valid model_adv320B0Span4p61_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true).bisect 1 true false) leaf_adv320B0Span4p61_0_17 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_0_18_valid : leaf_adv320B0Span4p61_0_18.Valid model_adv320B0Span4p61_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true).bisect 1 true true).bisect 0 false false) leaf_adv320B0Span4p61_0_18 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_0_19_valid : leaf_adv320B0Span4p61_0_19.Valid model_adv320B0Span4p61_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true).bisect 1 true true).bisect 0 false true) leaf_adv320B0Span4p61_0_19 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_0_20_valid : leaf_adv320B0Span4p61_0_20.Valid model_adv320B0Span4p61_0 (((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 2 false false) leaf_adv320B0Span4p61_0_20 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_0_21_valid : leaf_adv320B0Span4p61_0_21.Valid model_adv320B0Span4p61_0 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 2 false true).bisect 0 false false) leaf_adv320B0Span4p61_0_21 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_0_22_valid : leaf_adv320B0Span4p61_0_22.Valid model_adv320B0Span4p61_0 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 2 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 2 false true).bisect 0 false true).bisect 0 true false) leaf_adv320B0Span4p61_0_22 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_0_23_valid : leaf_adv320B0Span4p61_0_23.Valid model_adv320B0Span4p61_0 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 2 false true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 2 false true).bisect 0 false true).bisect 0 true true) leaf_adv320B0Span4p61_0_23 (by decide +kernel)

private theorem valid_adv320B0Span4p61_0 : tree_adv320B0Span4p61_0.Valid model_adv320B0Span4p61_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv320B0Span4p61_0_0_valid,leaf_adv320B0Span4p61_0_1_valid⟩,leaf_adv320B0Span4p61_0_2_valid⟩,leaf_adv320B0Span4p61_0_3_valid⟩,⟨⟨leaf_adv320B0Span4p61_0_4_valid,leaf_adv320B0Span4p61_0_5_valid⟩,leaf_adv320B0Span4p61_0_6_valid⟩⟩,⟨⟨⟨leaf_adv320B0Span4p61_0_7_valid,leaf_adv320B0Span4p61_0_8_valid⟩,⟨⟨leaf_adv320B0Span4p61_0_9_valid,leaf_adv320B0Span4p61_0_10_valid⟩,leaf_adv320B0Span4p61_0_11_valid⟩⟩,⟨⟨leaf_adv320B0Span4p61_0_12_valid,leaf_adv320B0Span4p61_0_13_valid⟩,⟨⟨leaf_adv320B0Span4p61_0_14_valid,⟨leaf_adv320B0Span4p61_0_15_valid,leaf_adv320B0Span4p61_0_16_valid⟩⟩,⟨leaf_adv320B0Span4p61_0_17_valid,⟨leaf_adv320B0Span4p61_0_18_valid,leaf_adv320B0Span4p61_0_19_valid⟩⟩⟩⟩⟩⟩,⟨leaf_adv320B0Span4p61_0_20_valid,⟨leaf_adv320B0Span4p61_0_21_valid,⟨leaf_adv320B0Span4p61_0_22_valid,leaf_adv320B0Span4p61_0_23_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B0Span4p61_0 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(129/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span4p61_0.orders model_adv320B0Span4p61_0.signs := by
    simpa only [model_adv320B0Span4p61_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span4p61_0.orders model_adv320B0Span4p61_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span4p61_0.orders model_adv320B0Span4p61_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span4p61_0.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span4p61_0_0_valid
    · exact cap_adv320B0Span4p61_0_1_valid
    · exact cap_adv320B0Span4p61_0_2_valid
    · exact cap_adv320B0Span4p61_0_3_valid
    · exact cap_adv320B0Span4p61_0_4_valid
    · exact cap_adv320B0Span4p61_0_5_valid
    · exact cap_adv320B0Span4p61_0_6_valid
    · exact cap_adv320B0Span4p61_0_7_valid
    · exact cap_adv320B0Span4p61_0_8_valid
  have hExtra : model_adv320B0Span4p61_0.extra.eval (chartPoint p X)≤model_adv320B0Span4p61_0.extra.bound := by
    simp only [model_adv320B0Span4p61_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span4p61_0.signs i (model_adv320B0Span4p61_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span4p61_0 p (16/5 : ℝ) (129/40:ℚ) (129/89:ℚ) supportGridAdverse375BLower320B0Span4N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span4N64,support_adv320B0Span4p61_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span4p61_0 valid_adv320B0Span4p61_0
private def cap_adv320B0Span4p61_1_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1474207/100000000:ℚ),(1474207/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p61_1_0_valid : cap_adv320B0Span4p61_1_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p61_1_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p61_1_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4872823010887/5000000000000:ℚ),(1462393/100000000:ℚ),(5824183/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p61_1_1_valid : cap_adv320B0Span4p61_1_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p61_1_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p61_1_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(1474207/100000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p61_1_2_valid : cap_adv320B0Span4p61_1_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p61_1_2) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p61_1_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4872823010887/5000000000000:ℚ),(5824183/50000000:ℚ),(1627757/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p61_1_3_valid : cap_adv320B0Span4p61_1_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p61_1_3) (p:=(16/5:ℚ)) (caps:=![⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p61_1_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(4595667/20000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p61_1_10_valid : cap_adv320B0Span4p61_1_10.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p61_1_10) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span4p61_1 : ChartReplay 64 150 12 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span4N64 (by decide) (129/89:ℚ) 8562491749255665673017172810896783128597951280372872575499644168393806856031276844046478752411515974359847218210059007032531959342933250071742563533943928361498998857694903531620100453031231276098961668216637070025800230538159274290591083093881387453835529635331111224908218779397750441189030776413789830714735430491631816613137953982451146139958960295439393841583742002596479844219676330697830060918855525461405223429445404306390343885115559238102548883887656559108281146183257245410782806094305333016395773981025213597642614077739383986862909182779290413119463005554669105830985719889489990564384551644446491958911959129617653836918655034105855787942889639342489575635066789196456098985880615916635466854625175620953777104998319017554419893953044539826827708957473472643409161692433868917126213378751858960188014881157014883754193829788564003369057540904819107147324477787322570056919633919014111684910443265016430632067564374285076212067842221805088232444862231376489390354007434693057364070470001097793055269659787633300047155791889046658553658167414249134762492080775460556667214598413869282617547596424164896408040431047538120920343088496392936944673896669294734913788539709537760287651912501187510307507386495650521269916691247102403334225021675415504638141415020857350241531480064740445834640375456077281729397073665501005341450476995158207481532794426452031508414165333148329392849143132065362547145090273867815937373675896867334577282324363054472832096933309862050842855235837701332364064958502174133683970649207466937452405925217205176723140677932777080025012983174667453843398083506326898282778851648033592826609162257018224524735738632031767680971190186232785620672787353749213277754625251081677722630487197512022525860045268370199544494466113249474815562666709203526503098138764990887598287608478255875347347012672577430255790377325489392605564275848101073024981319556808303633710993976624334104500314513593899939149217299430942179577721563177138255846699851398508488387379880530721231670168187089607651859035747019683354732508443199618131135212300403755456849682329456403971050260036539248249082309436207796928519601634914654617634106985905406421505637123181925893284374231289092126115098276725270744779635974427643296461362197374018550014424372201159323417700675313537782899222053246923520457020239286322609673935146893434570686403665975539658128534330343844153659747287354620340018507110626335706656963357829665450172883378279109533385295347278188245583363830104229433216475895174841136502265085109004668343026340648423629624660827978018641170917571793734573151590933114011726571642113940322726362262607981584553107955801481776292034819947226894997590581010879616887848934235606994153236867746990948509513198838020395304288853856704531896295261724203245820525835471699380470313567083844768812907191015049118142287635573205359949022454322497690519615317274634492201745454392806545672736456720718298445859245819276008829959952630509151014926351153131532280697072949055153875081489120623454743621153369051403472217581189475576085378838535670298786498636822713044029141580950700817426598311560957617530901938400487143793398253767438892204459420405074111541170870052715548312497749020797275909016807194884753361568263872225469876368838759715588293570734081044649827746777659002491126528239317574650644692034378899801517196386967811639453015926741629679976265034794130575145244723884746549983465596858375734899391577277344873891065499850352265640881573351570962860302924565870470952030272352247143998784585752039842168522848739339352734022901346058738083958725890583987187341306187010663658480545261620404597016945775805021494432332526381180093991194384698051796320551314521684453005737345199980257692779825538806469220014919800866659772928860800401132435766773059919053927366711593724427889688186604858268719018340235713453746299178458816456677574102772429450960788937683 j.val
  caps := ![cap_adv320B0Span4p61_1_0,cap_adv320B0Span4p61_1_1,cap_adv320B0Span4p61_1_2,cap_adv320B0Span4p61_1_3,cap_adv320B0Span4p61_0_0,cap_adv320B0Span4p61_0_1,cap_adv320B0Span4p61_0_2,cap_adv320B0Span4p61_0_3,cap_adv320B0Span4p61_0_4,cap_adv320B0Span4p61_0_5,cap_adv320B0Span4p61_1_10,cap_adv320B0Span4p61_0_6]
  extra := asRow 0 0

private def leaf_adv320B0Span4p61_1_0 : ReplayLeaf 150 12 := (decodeReplayLeaf 16 3452457226464763729164288991735587003978397145998526447770133961888073985598362071876830848963216272601992759448874919468287879245163609956380858836045087209244141046714814912611508854200270460567735716507197093549162765004590615315250987819270400 (-994106750143548381/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_1_1 : ReplayLeaf 150 12 := (decodeReplayLeaf 16 3385642367406875355496225086273316025616501583380473666204579296527598020707568223226854407629800765928927235870525191536370049485114199656856744257232836644888118066584270104668481574186763765187558609967793668282305330941302046778277640998158592 (-974867952165567603/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_1_2 : ReplayLeaf 150 12 := (decodeReplayLeaf 16 3397668704469064535025630330200987808593614005495350969404335795795001667905397205974571510122215219333406764174837139304862745587640923967993232125726581038686345608286077864783541130450513526895176302543621954269370838478463129455641407171133570 (-978330829600988097/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_1_3 : ReplayLeaf 150 12 := (decodeReplayLeaf 16 3414950244359236049035073378575519619064950864991637446067211346515740532118381447028098984264825610373481638559304897600282987906012732170525536452126949077137941478108593058145682122104193223768868738340120121610742282096880170660880598149300482 (-983306911341114519/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_1_4 : ReplayLeaf 150 12 := (decodeReplayLeaf 16 3427527552160872970384919164323922117897676490291635738746959206141959818529629903979147035427610780377435043505393133786278909002509107130543132286127277559400674252262731124836929420372417342868843139553584650360065571940223084216780331743379714 (-986928443325907803/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_1_5 : ReplayLeaf 150 12 := (decodeReplayLeaf 16 3440927734618618384581291574539869718181146243157686349110913689299419101046618281595896189232156080350068152704209703563759997220695937258103587466302109270565966135981151013536669982095212650345598021259499343010608325654997496357696768255864960 (-247696725381504021/62500000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_1_6 : ReplayLeaf 150 12 := (decodeReplayLeaf 16 3450854845293293035196321103173307680460193453651456723193456481067443412478778221683808321165498140652984962243944267431741179895882126422128191410415196188451219867593057386085180309361442626559701371838268862264196141748737363415133411663872258 (-496822663771080303/125000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_1_7 : ReplayLeaf 150 12 := (decodeReplayLeaf 16 3431368015911035724694819084178795880150084682277059022714947831841420051636296289419908849547333654778165939502111790142673149776200320727120749706406514937116494641338986821105187074111327541509842137238644919363839579914800300827574563605438592 (-494017138586625789/125000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_1_8 : ReplayLeaf 150 12 := (decodeReplayLeaf 16 3352975816794059888810021877621263264102377234390259525797173995399817775520922388969998967699544738167110050763687733458778350202416413838238456147271958406132795918007410410314353089958937460627769888795394180474567268516589027806449894056198404 (-3861847487793231/1000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_1_9 : ReplayLeaf 150 12 := (decodeReplayLeaf 16 3443105779020482722804014836039447140385498347160813418408724508870594219742068405569600304537403485022357448885383100028796578415444818768134886547275166485772806058937318144486189630489581375253923635152737145243313669332145102919358347749814402 (-991414056633283347/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_1_10 : ReplayLeaf 150 12 := (decodeReplayLeaf 16 3415411196903840241377339025397551893543244282327406027326564710388333485204642561220840502866388760680561438607066264781834258394430560464891463100572171157815476523401559823097929753487233494726488285472016877300101121082723194997308293278007558 (-983439632956579203/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_1_11 : ReplayLeaf 150 12 := (decodeReplayLeaf 16 2924185059319494151149313427743931499951086462894185987330686068993887639994672951464343812356500152818779761450020196335921949954855969200089463154298375200005435661664102859253932668766621795328823628172238076476601204975614476149373683092197505 (-485010101962444809873/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_1_12 : ReplayLeaf 150 12 := (decodeReplayLeaf 16 3412245452864105237329854549588484219324366618667450190290766712672395264707920981750202956765277902673553684501455153078617770686949596129187883774477149502647768970655543837068166680391986227764595446374431553262145482640076973574836922116608262 (-994107260608919250693/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_1_13 : ReplayLeaf 150 12 := (decodeReplayLeaf 16 3251552139544329408265046669371465831743384029972489675800058501030439539132641766212567350265959898057016841128602892120072074102603238798525918640452758130142593714193190745344057048301855184652031960380562681224880344562388909790589041846153476 (-39166832367610306509/10000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_1_14 : ReplayLeaf 150 12 := (decodeReplayLeaf 16 2989282461863082633243428116671688354077244273007855612570296513159731850452279072771818185465675683461251796732482794336063907305742419598291507599346909841258985177396266734210154711952093442871606905240480529184001776832609087213124071015493761 (-97293541944050689521/25000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_1_15 : ReplayLeaf 150 12 := (decodeReplayLeaf 16 2428320874899247260928924445448320670910872345204537334181716426478399925136576688798792096749215393590637396951950979805466730391318959115553654479711018884592916487945514233803225853484162978159643766694790171912809542569463729632546047241421060 (-9636466612404837/2500000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_1_16 : ReplayLeaf 150 12 := (decodeReplayLeaf 16 2127549534896994366370353396060624154364374042210643836931088930758955437714470055275565851903644520760682024595992506725338169541385917906462599912829189651707342893183728537712516137740594380465031585600305362974878301668579312799237593047502977 (-30020601374754573357/7812500000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_1_17 : ReplayLeaf 150 12 := (decodeReplayLeaf 16 3399296429304765982058772419019237781792096205769680893364364486335479702883598897767692205546134122206381562786001524350163966788961713368093988671989851814516781232889989687834136659830449186342053688213692207711501201954139611793655758704017671 (-994502505689347048809/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_1_18 : ReplayLeaf 150 12 := (decodeReplayLeaf 16 3333000034415965801221919732834395703330650438498846292121242420739604356499744814616791784700914582727243189161363230012572367709915378100435314664501197247239657792917428922029182003758408904082379905216684177042035758359826964750886362697867528 (-122586239020776909/31250000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_1_19 : ReplayLeaf 150 12 := (decodeReplayLeaf 16 3008435161209618072632394376395180184074802903323313992864433729055136023392910599236436854036751828247346089941221831855784783272730450839490202446618905606461828985213571140427006604211858073332559967741784899798472683528577662943172028594524424 (-19487995524921003/5000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_1_20 : ReplayLeaf 150 12 := (decodeReplayLeaf 16 2364041658564118919024681240673863539166455793261795626115276524562636970297684670021717276664836611003337168905689198313646264870425875489732272078110038374650152832983867180628888045531208894735860627518895833693871387450160201269579235044860032 (-4841934584546872347/1250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_1_21 : ReplayLeaf 150 12 := (decodeReplayLeaf 16 1641034948588899129756054425269555502551719533279711151687872689407975894290427641047484105709357577832311625675006225292545083746663298728536275061668457095279293400988322009884868773974477355748428198782277620408212168846095003447216904444903688 (-989022752687575268511/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_1_22 : ReplayLeaf 150 12 := (decodeReplayLeaf 16 3336969769086559467720705336247947225986555129831074349992476740615995280365957979168066787183534388362825479721195640627879576936871354493328162773488565907868184477904930975747852405927735997493604050546162548498044255356695829204948948551348355 (-48042654024746634867/12500000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_1_23 : ReplayLeaf 150 12 := (decodeReplayLeaf 16 2755598614149454159833100901715178782611935243019322792897843589808945523636469366010541940656018875333180178977717947431903136242828850288800950775050267030659762265828972715674472586032801758366038384499617845738948545186569369176515321521099015 (-611831132725743009/156250000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_1_24 : ReplayLeaf 150 12 := (decodeReplayLeaf 16 2170274186202386734441197643797898706006288667362104005538258222511882427900347127461979380502785485342635601883212188743624736564858564650723835571099423898918484013043460104118678359330212699793119319776362361978621118539857775214354668954423427 (-19227718765924593/5000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_1_25 : ReplayLeaf 150 12 := (decodeReplayLeaf 16 2428250834700771148966704928397103560520324737714489222283275686876602352097454901955460896315265525656937694031523271095635254070194697165225859347396133610332466285060229799509752410461959994067559120156587461438024347373754732106279568939802888 (-7849210264911690387/2000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_1_26 : ReplayLeaf 150 12 := (decodeReplayLeaf 16 1770304514579649821251703323070006322750390605295083823733493123362494537382973362026257713050570407777063467868864080027834095520913793667083255367966141181878849564525164443706868661517266329201080409929533717479441417598851381446150292535251208 (-39717040693591317/10000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_1_27 : ReplayLeaf 150 12 := (decodeReplayLeaf 16 1529720027289000996540562947896718607129088675265267637745022204002315754892355723015137961125329253888489709513671224370446460766925367638544042671494030861443046300133001871494931165323024234912410560105781368645530679501107110551603192671068424 (-3952835617889863293/1000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_1_28 : ReplayLeaf 150 12 := (decodeReplayLeaf 16 3448557375711058478233685428208730117964662118078849190481148446237840275702460312664247259238350861595745240288586695275095890695376883088948307764849546739149779976281228370084862101404135893270624392352694387643486524009576894145102336544669956 (-992983811330500647/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_1_29 : ReplayLeaf 150 12 := (decodeReplayLeaf 16 3345631936585772155362186050500017916315965512561855315209450518593244942605179436620694640389340728573583104712746873664603344689180766868427896395013058297069794851126969180241526731774260830008713122279369934161496178914697537546581599075369220 (-120418411648123256343/31250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_1_30 : ReplayLeaf 150 12 := (decodeReplayLeaf 16 2589949533524823291508315884734877913778390192192587536966035851123450203528954784926679380339459267315789925287848884001757122951270270555139426149249091859337592670763346606616922058835448732089676296826801772743390336909721106611451721839317122 (-494069165311242942273/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_1_31 : ReplayLeaf 150 12 := (decodeReplayLeaf 16 2426825807085056778669946420095239799208638752716548297248475055457696687570140034759900609216683388677916566209057484307642989489734254846028436677073185863196775643186211115060916239540228364988827888695693509438887905706488935082882699417551108 (-993067951543306053/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_1_32 : ReplayLeaf 150 12 := (decodeReplayLeaf 16 1645899629774724714722407403810741284011624721515800472048589276610560792881353414104265873272238148720232310824104857671849078187031682826035794070613395125536547140063465434241913772629075436045041814110802342242348475436405814397304988584239234 (-972116798566173425121/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_1_33 : ReplayLeaf 150 12 := (decodeReplayLeaf 16 2502062081855426707064359333184770205639752830994562108264188454447159202808192055362765176280832230882576508419405716934738706913369375632405856796128238321272371432704949049956963878201866326846279522922401250498608230605101059817525789590605952 (-124164404851103792457/31250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_1_34 : ReplayLeaf 150 12 := (decodeReplayLeaf 16 1645899629774724714722401628702195725708129554617402421811690071045779210556252863739909964268813008601217961551842423267747456095376845793240394540967213612327242066836647052618564500112814671469482579951948126631116690262605962642529649995616384 (-243029200933233560727/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_1_35 : ReplayLeaf 150 12 := (decodeReplayLeaf 16 1645899629774724714722401628702195725708129554617402421811690071045779210556252550760866888294933763561830566588467874537506066762527232440239391399625153679699444140660897818716651714740687933956276590629278004424946911404714342944400226053329024 (-121514600683368640803/31250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p61_1_36 : ReplayLeaf 150 12 := (decodeReplayLeaf 16 1409987414987808229570789219653791889925965077840752202224955519747671148073351285236308377143133039176619759136696767099774546479700794228966839878254621075298901682635970434557590451761573287649581948628811873035510064737237319497012871413649536 (-243875864049123849807/62500000000000000000:ℚ) true)

private def tree_adv320B0Span4p61_1 : ChartTree 150 12 :=
  .split 2 true
    (.split 0 false
      (.split 1 false
        (.split 2 false
          (.split 0 true
            (.split 1 true
              (.split 2 false
                (.split 0 false
                  (.split 1 false
                    (.split 2 true
                      (.split 0 true
                        (.split 1 true
                          (.leaf leaf_adv320B0Span4p61_1_0)
                          (.leaf leaf_adv320B0Span4p61_1_1))
                        (.leaf leaf_adv320B0Span4p61_1_2))
                      (.leaf leaf_adv320B0Span4p61_1_3))
                    (.leaf leaf_adv320B0Span4p61_1_4))
                  (.leaf leaf_adv320B0Span4p61_1_5))
                (.split 0 false
                  (.leaf leaf_adv320B0Span4p61_1_6)
                  (.leaf leaf_adv320B0Span4p61_1_7)))
              (.leaf leaf_adv320B0Span4p61_1_8))
            (.leaf leaf_adv320B0Span4p61_1_9))
          (.split 1 true
            (.leaf leaf_adv320B0Span4p61_1_10)
            (.leaf leaf_adv320B0Span4p61_1_11)))
        (.split 2 false
          (.split 1 true
            (.leaf leaf_adv320B0Span4p61_1_12)
            (.split 0 true
              (.leaf leaf_adv320B0Span4p61_1_13)
              (.leaf leaf_adv320B0Span4p61_1_14)))
          (.split 0 true
            (.leaf leaf_adv320B0Span4p61_1_15)
            (.leaf leaf_adv320B0Span4p61_1_16))))
      (.split 1 false
        (.split 2 false
          (.split 0 true
            (.leaf leaf_adv320B0Span4p61_1_17)
            (.split 1 true
              (.leaf leaf_adv320B0Span4p61_1_18)
              (.leaf leaf_adv320B0Span4p61_1_19)))
          (.split 0 true
            (.leaf leaf_adv320B0Span4p61_1_20)
            (.leaf leaf_adv320B0Span4p61_1_21)))
        (.split 0 true
          (.split 2 false
            (.split 1 true
              (.leaf leaf_adv320B0Span4p61_1_22)
              (.leaf leaf_adv320B0Span4p61_1_23))
            (.leaf leaf_adv320B0Span4p61_1_24))
          (.split 2 false
            (.split 1 true
              (.leaf leaf_adv320B0Span4p61_1_25)
              (.leaf leaf_adv320B0Span4p61_1_26))
            (.leaf leaf_adv320B0Span4p61_1_27)))))
    (.split 0 false
      (.split 1 true
        (.split 0 true
          (.split 1 false
            (.leaf leaf_adv320B0Span4p61_1_28)
            (.leaf leaf_adv320B0Span4p61_1_29))
          (.leaf leaf_adv320B0Span4p61_1_30))
        (.split 0 true
          (.leaf leaf_adv320B0Span4p61_1_31)
          (.leaf leaf_adv320B0Span4p61_1_32)))
      (.split 1 false
        (.split 1 true
          (.leaf leaf_adv320B0Span4p61_1_33)
          (.leaf leaf_adv320B0Span4p61_1_34))
        (.split 1 true
          (.leaf leaf_adv320B0Span4p61_1_35)
          (.leaf leaf_adv320B0Span4p61_1_36))))

private def supportIndex_adv320B0Span4p61_1 {n : ℕ} (start : ℕ) (h : start+n≤150)
    (j : Fin n) : Fin 150 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_adv320B0Span4p61_1_through64 : ∀ j : Fin 64, ((model_adv320B0Span4p61_1.support (supportIndex_adv320B0Span4p61_1 0 (by decide) j)).witness).Valid supportGridAdverse375BLower320B0Span4N64 (129/89:ℚ) := by
  decide +kernel

private theorem support_adv320B0Span4p61_1_through128 : ∀ j : Fin 64, ((model_adv320B0Span4p61_1.support (supportIndex_adv320B0Span4p61_1 64 (by decide) j)).witness).Valid supportGridAdverse375BLower320B0Span4N64 (129/89:ℚ) := by
  decide +kernel

private theorem support_adv320B0Span4p61_1_through150 : ∀ j : Fin 22, ((model_adv320B0Span4p61_1.support (supportIndex_adv320B0Span4p61_1 128 (by decide) j)).witness).Valid supportGridAdverse375BLower320B0Span4N64 (129/89:ℚ) := by
  decide +kernel

private theorem support_adv320B0Span4p61_1 : ∀ j, ((model_adv320B0Span4p61_1.support j).witness).Valid supportGridAdverse375BLower320B0Span4N64 (129/89:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_adv320B0Span4p61_1 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_adv320B0Span4p61_1_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_adv320B0Span4p61_1 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_adv320B0Span4p61_1_through128 a
    rwa [hEq] at hValid
  by_cases ht150 : j.val<150
  · let a : Fin 22 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_adv320B0Span4p61_1 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_adv320B0Span4p61_1_through150 a
    rwa [hEq] at hValid
  omega

private theorem leaf_adv320B0Span4p61_1_0_valid : leaf_adv320B0Span4p61_1_0.Valid model_adv320B0Span4p61_1 (((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_1) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false) leaf_adv320B0Span4p61_1_0 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_1_1_valid : leaf_adv320B0Span4p61_1_1.Valid model_adv320B0Span4p61_1 (((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_1) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) leaf_adv320B0Span4p61_1_1 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_1_2_valid : leaf_adv320B0Span4p61_1_2.Valid model_adv320B0Span4p61_1 ((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_1) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true) leaf_adv320B0Span4p61_1_2 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_1_3_valid : leaf_adv320B0Span4p61_1_3.Valid model_adv320B0Span4p61_1 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_1) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true true) leaf_adv320B0Span4p61_1_3 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_1_4_valid : leaf_adv320B0Span4p61_1_4.Valid model_adv320B0Span4p61_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) leaf_adv320B0Span4p61_1_4 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_1_5_valid : leaf_adv320B0Span4p61_1_5.Valid model_adv320B0Span4p61_1 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true) leaf_adv320B0Span4p61_1_5 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_1_6_valid : leaf_adv320B0Span4p61_1_6.Valid model_adv320B0Span4p61_1 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 false true).bisect 0 false false) leaf_adv320B0Span4p61_1_6 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_1_7_valid : leaf_adv320B0Span4p61_1_7.Valid model_adv320B0Span4p61_1 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 false true).bisect 0 false true) leaf_adv320B0Span4p61_1_7 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_1_8_valid : leaf_adv320B0Span4p61_1_8.Valid model_adv320B0Span4p61_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) leaf_adv320B0Span4p61_1_8 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_1_9_valid : leaf_adv320B0Span4p61_1_9.Valid model_adv320B0Span4p61_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_adv320B0Span4p61_1_9 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_1_10_valid : leaf_adv320B0Span4p61_1_10.Valid model_adv320B0Span4p61_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 1 true false) leaf_adv320B0Span4p61_1_10 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_1_11_valid : leaf_adv320B0Span4p61_1_11.Valid model_adv320B0Span4p61_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 1 true true) leaf_adv320B0Span4p61_1_11 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_1_12_valid : leaf_adv320B0Span4p61_1_12.Valid model_adv320B0Span4p61_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true false) leaf_adv320B0Span4p61_1_12 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_1_13_valid : leaf_adv320B0Span4p61_1_13.Valid model_adv320B0Span4p61_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false) leaf_adv320B0Span4p61_1_13 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_1_14_valid : leaf_adv320B0Span4p61_1_14.Valid model_adv320B0Span4p61_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true) leaf_adv320B0Span4p61_1_14 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_1_15_valid : leaf_adv320B0Span4p61_1_15.Valid model_adv320B0Span4p61_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 0 true false) leaf_adv320B0Span4p61_1_15 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_1_16_valid : leaf_adv320B0Span4p61_1_16.Valid model_adv320B0Span4p61_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 0 true true) leaf_adv320B0Span4p61_1_16 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_1_17_valid : leaf_adv320B0Span4p61_1_17.Valid model_adv320B0Span4p61_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false) leaf_adv320B0Span4p61_1_17 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_1_18_valid : leaf_adv320B0Span4p61_1_18.Valid model_adv320B0Span4p61_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 true false) leaf_adv320B0Span4p61_1_18 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_1_19_valid : leaf_adv320B0Span4p61_1_19.Valid model_adv320B0Span4p61_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 true true) leaf_adv320B0Span4p61_1_19 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_1_20_valid : leaf_adv320B0Span4p61_1_20.Valid model_adv320B0Span4p61_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false) leaf_adv320B0Span4p61_1_20 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_1_21_valid : leaf_adv320B0Span4p61_1_21.Valid model_adv320B0Span4p61_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true) leaf_adv320B0Span4p61_1_21 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_1_22_valid : leaf_adv320B0Span4p61_1_22.Valid model_adv320B0Span4p61_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 1 true false) leaf_adv320B0Span4p61_1_22 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_1_23_valid : leaf_adv320B0Span4p61_1_23.Valid model_adv320B0Span4p61_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 1 true true) leaf_adv320B0Span4p61_1_23 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_1_24_valid : leaf_adv320B0Span4p61_1_24.Valid model_adv320B0Span4p61_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false true) leaf_adv320B0Span4p61_1_24 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_1_25_valid : leaf_adv320B0Span4p61_1_25.Valid model_adv320B0Span4p61_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false).bisect 1 true false) leaf_adv320B0Span4p61_1_25 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_1_26_valid : leaf_adv320B0Span4p61_1_26.Valid model_adv320B0Span4p61_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false).bisect 1 true true) leaf_adv320B0Span4p61_1_26 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_1_27_valid : leaf_adv320B0Span4p61_1_27.Valid model_adv320B0Span4p61_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true) leaf_adv320B0Span4p61_1_27 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_1_28_valid : leaf_adv320B0Span4p61_1_28.Valid model_adv320B0Span4p61_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false) leaf_adv320B0Span4p61_1_28 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_1_29_valid : leaf_adv320B0Span4p61_1_29.Valid model_adv320B0Span4p61_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_adv320B0Span4p61_1_29 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_1_30_valid : leaf_adv320B0Span4p61_1_30.Valid model_adv320B0Span4p61_1 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 1 true false).bisect 0 true true) leaf_adv320B0Span4p61_1_30 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_1_31_valid : leaf_adv320B0Span4p61_1_31.Valid model_adv320B0Span4p61_1 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 1 true true).bisect 0 true false) leaf_adv320B0Span4p61_1_31 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_1_32_valid : leaf_adv320B0Span4p61_1_32.Valid model_adv320B0Span4p61_1 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 1 true true).bisect 0 true true) leaf_adv320B0Span4p61_1_32 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_1_33_valid : leaf_adv320B0Span4p61_1_33.Valid model_adv320B0Span4p61_1 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 1 false false).bisect 1 true false) leaf_adv320B0Span4p61_1_33 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_1_34_valid : leaf_adv320B0Span4p61_1_34.Valid model_adv320B0Span4p61_1 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 1 false false).bisect 1 true true) leaf_adv320B0Span4p61_1_34 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_1_35_valid : leaf_adv320B0Span4p61_1_35.Valid model_adv320B0Span4p61_1 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 1 true false) leaf_adv320B0Span4p61_1_35 (by decide +kernel)
private theorem leaf_adv320B0Span4p61_1_36_valid : leaf_adv320B0Span4p61_1_36.Valid model_adv320B0Span4p61_1 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p61_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 1 true true) leaf_adv320B0Span4p61_1_36 (by decide +kernel)

private theorem valid_adv320B0Span4p61_1 : tree_adv320B0Span4p61_1.Valid model_adv320B0Span4p61_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B0Span4p61_1_0_valid,leaf_adv320B0Span4p61_1_1_valid⟩,leaf_adv320B0Span4p61_1_2_valid⟩,leaf_adv320B0Span4p61_1_3_valid⟩,leaf_adv320B0Span4p61_1_4_valid⟩,leaf_adv320B0Span4p61_1_5_valid⟩,⟨leaf_adv320B0Span4p61_1_6_valid,leaf_adv320B0Span4p61_1_7_valid⟩⟩,leaf_adv320B0Span4p61_1_8_valid⟩,leaf_adv320B0Span4p61_1_9_valid⟩,⟨leaf_adv320B0Span4p61_1_10_valid,leaf_adv320B0Span4p61_1_11_valid⟩⟩,⟨⟨leaf_adv320B0Span4p61_1_12_valid,⟨leaf_adv320B0Span4p61_1_13_valid,leaf_adv320B0Span4p61_1_14_valid⟩⟩,⟨leaf_adv320B0Span4p61_1_15_valid,leaf_adv320B0Span4p61_1_16_valid⟩⟩⟩,⟨⟨⟨leaf_adv320B0Span4p61_1_17_valid,⟨leaf_adv320B0Span4p61_1_18_valid,leaf_adv320B0Span4p61_1_19_valid⟩⟩,⟨leaf_adv320B0Span4p61_1_20_valid,leaf_adv320B0Span4p61_1_21_valid⟩⟩,⟨⟨⟨leaf_adv320B0Span4p61_1_22_valid,leaf_adv320B0Span4p61_1_23_valid⟩,leaf_adv320B0Span4p61_1_24_valid⟩,⟨⟨leaf_adv320B0Span4p61_1_25_valid,leaf_adv320B0Span4p61_1_26_valid⟩,leaf_adv320B0Span4p61_1_27_valid⟩⟩⟩⟩,⟨⟨⟨⟨leaf_adv320B0Span4p61_1_28_valid,leaf_adv320B0Span4p61_1_29_valid⟩,leaf_adv320B0Span4p61_1_30_valid⟩,⟨leaf_adv320B0Span4p61_1_31_valid,leaf_adv320B0Span4p61_1_32_valid⟩⟩,⟨⟨leaf_adv320B0Span4p61_1_33_valid,leaf_adv320B0Span4p61_1_34_valid⟩,⟨leaf_adv320B0Span4p61_1_35_valid,leaf_adv320B0Span4p61_1_36_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B0Span4p61_1 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(129/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span4p61_1.orders model_adv320B0Span4p61_1.signs := by
    simpa only [model_adv320B0Span4p61_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span4p61_1.orders model_adv320B0Span4p61_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span4p61_1.orders model_adv320B0Span4p61_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span4p61_1.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span4p61_1_0_valid
    · exact cap_adv320B0Span4p61_1_1_valid
    · exact cap_adv320B0Span4p61_1_2_valid
    · exact cap_adv320B0Span4p61_1_3_valid
    · exact cap_adv320B0Span4p61_0_0_valid
    · exact cap_adv320B0Span4p61_0_1_valid
    · exact cap_adv320B0Span4p61_0_2_valid
    · exact cap_adv320B0Span4p61_0_3_valid
    · exact cap_adv320B0Span4p61_0_4_valid
    · exact cap_adv320B0Span4p61_0_5_valid
    · exact cap_adv320B0Span4p61_1_10_valid
    · exact cap_adv320B0Span4p61_0_6_valid
  have hExtra : model_adv320B0Span4p61_1.extra.eval (chartPoint p X)≤model_adv320B0Span4p61_1.extra.bound := by
    simp only [model_adv320B0Span4p61_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span4p61_1.signs i (model_adv320B0Span4p61_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span4p61_1 p (16/5 : ℝ) (129/40:ℚ) (129/89:ℚ) supportGridAdverse375BLower320B0Span4N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span4N64,support_adv320B0Span4p61_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span4p61_1 valid_adv320B0Span4p61_1
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (16/5 : ℝ)≤p) (hb : p≤(129/40 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,true],![true,true,true]],![![true,true,true],![false,false,true],![true,false,true]]]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span4p61_0 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span4p61_1 p ha hb X h

#print axioms solution
