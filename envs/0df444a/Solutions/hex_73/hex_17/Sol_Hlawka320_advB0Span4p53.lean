-- Prove2me | solution 1 for Hlawka320.advB0Span4p53
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T12:55:30.026317+00:00
-- url     : https://prove2.me/submissions/1a804869-25bd-4506-a709-17ddef76abe8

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
private def cap_adv320B0Span4p53_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p53_0_0_valid : cap_adv320B0Span4p53_0_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p53_0_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p53_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1474207/100000000:ℚ),(1474207/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p53_0_1_valid : cap_adv320B0Span4p53_0_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p53_0_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p53_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(1474207/100000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p53_0_2_valid : cap_adv320B0Span4p53_0_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p53_0_2) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p53_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4872823010887/5000000000000:ℚ),(1462393/100000000:ℚ),(5824183/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p53_0_3_valid : cap_adv320B0Span4p53_0_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p53_0_3) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p53_0_4 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4872823010887/5000000000000:ℚ),(5824183/50000000:ℚ),(1627757/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p53_0_4_valid : cap_adv320B0Span4p53_0_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p53_0_4) (p:=(16/5:ℚ)) (caps:=![⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p53_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(3066149/50000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p53_0_5_valid : cap_adv320B0Span4p53_0_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p53_0_5) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p53_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(10452569/25000000:ℚ),(4595667/20000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p53_0_6_valid : cap_adv320B0Span4p53_0_6.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p53_0_6) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p53_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p53_0_7_valid : cap_adv320B0Span4p53_0_7.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p53_0_7) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p53_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(39062500081/39062500000:ℚ),(24185781/100000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p53_0_8_valid : cap_adv320B0Span4p53_0_8.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p53_0_8) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span4p53_0 : ChartReplay 64 45 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span4N64 (by decide) (129/89:ℚ) 5568792573290631832803376702458784740220794437301892363277139770568621520031448794486677992426657588821979692268859976545982452601772816127236781943027052491424356745354579091480849465416279760046695031535445678163303666049545408211789793182430851332920388672787854799143069476046894485290707203772082425489529343752575343384567924499627104782388378862641907109235348789961211049618762727157889707227253362215657257861095125430016558723715634868921075332302393494027800030295291906933037926784136766382814182021626407860835651392615769702553435695874485904935838871589996760741366447013286157127451939212028328910096469961044997372062066229988099079934345900986482775433981491203181252466895392869282391395118714498251919574926933431918279056480001009249977780896322234357351914587798624030429016105793865836943790297641419569036918143717693452742393943676363538223550453322122537499904300492105241459636565714647246353132620569870246705100790485452428507116730195491191713002929835749831405122119841819687520598196509928252657603459095254287070759920149297224465702906118001328289380735518474495840700374049152626856560044400137819050597702514762685818873691934076 j.val
  caps := ![cap_adv320B0Span4p53_0_0,cap_adv320B0Span4p53_0_1,cap_adv320B0Span4p53_0_2,cap_adv320B0Span4p53_0_3,cap_adv320B0Span4p53_0_4,cap_adv320B0Span4p53_0_5,cap_adv320B0Span4p53_0_6,cap_adv320B0Span4p53_0_7,cap_adv320B0Span4p53_0_8]
  extra := asRow 0 0

private def leaf_adv320B0Span4p53_0_0 : ReplayLeaf 45 9 := (decodeReplayLeaf 16 3452346891663444421480351200994019722057995758868565712358095231312338881718521323364089144793888134915307647338925807186997708671407397302338415211774419624093502074551579313903382667374394710191939447760856154513255566567863272201839047288226048 (-3976299943300203/1000000000000000:ℚ) true)
private def leaf_adv320B0Span4p53_0_1 : ReplayLeaf 45 9 := (decodeReplayLeaf 16 3388440719479517970331915513464953059676522223716737797502328319005185046341781778241565171721249740504826943659094557605288837542101912115473554393803453649895097409982407583535266203633730867726637869671370694421499099079491690936470842522878208 (-48783685016871194223/12500000000000000000:ℚ) true)
private def leaf_adv320B0Span4p53_0_2 : ReplayLeaf 45 9 := (decodeReplayLeaf 16 3355900913234790090620508499792799144110509981420040262713285190064032231217521163173695865194100516113096817524000998688494801680911110094715036787287898557972911292766791045053968952630522310207205328878218419619659968268315775316405592294891648 (-193260827816023587/50000000000000000:ℚ) true)
private def leaf_adv320B0Span4p53_0_3 : ReplayLeaf 45 9 := (decodeReplayLeaf 16 3425101593066148520751396077918468969187414029559370201831114955407965976391220662646328089916672260814498778233218374811154646112056800947145985604952239451821661807882535724974219556891671957770136925223444725724611799133173382152475113358995712 (-1972459783278839105787/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p53_0_4 : ReplayLeaf 45 9 := (decodeReplayLeaf 16 3190290798819500476918881557666022640227779419161970063365997319192251259427396116507130247191477224506949184156222304146326200577111545785166319971877679891148892163240834475430203697648996135981203360282413689121157970900115628378766879982116994 (-183723609626162954337/50000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p53_0_5 : ReplayLeaf 45 9 := (decodeReplayLeaf 16 3157298140625827612535044645099324711507344209808032138721205460241562147904173133181418063205520065147246127498978985196166518224877125916141536897100171286248732076191281870984041513432445734515425918978953865552388708810538596174584361881960578 (-56819880835045431/15625000000000000:ℚ) true)
private def leaf_adv320B0Span4p53_0_6 : ReplayLeaf 45 9 := (decodeReplayLeaf 16 3308966348504562338440741611949672516775202743498270000475043150702262088349740022584318825808874363330675824220066232940077437151623920710501755076447706841823236307272534835774032588162095718259276608533248740799961654594544865695455228277854336 (-7622317631756781/2000000000000000:ℚ) true)
private def leaf_adv320B0Span4p53_0_7 : ReplayLeaf 45 9 := (decodeReplayLeaf 16 3296367447796812585205876620928914810201208372841608407261319113142561431913598753000334577662348628374032358114530343894002856024212305719033724893553330425935972455732724019247082456727623098075323843064006746028248947331460019175074173576581254 (-949161983927702193/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p53_0_8 : ReplayLeaf 45 9 := (decodeReplayLeaf 16 3338939958976024969189744226665028566162061123245160842387645004226333955655697061161851594020550736628719147625828974854601646268168025582900162182740480424776959157476595597052401149493370063230996260481455366424880415798465485486355455180546176 (-961420367550961389/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p53_0_9 : ReplayLeaf 45 9 := (decodeReplayLeaf 16 3443519873135537343295293022445374680328760331672293720984886726901666786099030137593337972736399699664770879056230422651471872080691966645361702973155181638326894022670912346850642957485449098787050127626084750816176228348879136489046408518721668 (-991533295534612929/250000000000000000:ℚ) true)

private def tree_adv320B0Span4p53_0 : ChartTree 45 9 :=
  .split 1 false
    (.split 2 false
      (.split 1 true
        (.split 0 false
          (.split 2 true
            (.split 0 true
              (.split 1 false
                (.split 2 false
                  (.split 1 true
                    (.leaf leaf_adv320B0Span4p53_0_0)
                    (.leaf leaf_adv320B0Span4p53_0_1))
                  (.leaf leaf_adv320B0Span4p53_0_2))
                (.leaf leaf_adv320B0Span4p53_0_3))
              (.leaf leaf_adv320B0Span4p53_0_4))
            (.leaf leaf_adv320B0Span4p53_0_5))
          (.leaf leaf_adv320B0Span4p53_0_6))
        (.leaf leaf_adv320B0Span4p53_0_7))
      (.leaf leaf_adv320B0Span4p53_0_8))
    (.leaf leaf_adv320B0Span4p53_0_9)

private theorem support_adv320B0Span4p53_0 : ∀ j, ((model_adv320B0Span4p53_0.support j).witness).Valid supportGridAdverse375BLower320B0Span4N64 (129/89:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span4p53_0_0_valid : leaf_adv320B0Span4p53_0_0.Valid model_adv320B0Span4p53_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p53_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false) leaf_adv320B0Span4p53_0_0 (by decide +kernel)
private theorem leaf_adv320B0Span4p53_0_1_valid : leaf_adv320B0Span4p53_0_1.Valid model_adv320B0Span4p53_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p53_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_adv320B0Span4p53_0_1 (by decide +kernel)
private theorem leaf_adv320B0Span4p53_0_2_valid : leaf_adv320B0Span4p53_0_2.Valid model_adv320B0Span4p53_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p53_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_adv320B0Span4p53_0_2 (by decide +kernel)
private theorem leaf_adv320B0Span4p53_0_3_valid : leaf_adv320B0Span4p53_0_3.Valid model_adv320B0Span4p53_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p53_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false true) leaf_adv320B0Span4p53_0_3 (by decide +kernel)
private theorem leaf_adv320B0Span4p53_0_4_valid : leaf_adv320B0Span4p53_0_4.Valid model_adv320B0Span4p53_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p53_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true true) leaf_adv320B0Span4p53_0_4 (by decide +kernel)
private theorem leaf_adv320B0Span4p53_0_5_valid : leaf_adv320B0Span4p53_0_5.Valid model_adv320B0Span4p53_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p53_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true true) leaf_adv320B0Span4p53_0_5 (by decide +kernel)
private theorem leaf_adv320B0Span4p53_0_6_valid : leaf_adv320B0Span4p53_0_6.Valid model_adv320B0Span4p53_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p53_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_adv320B0Span4p53_0_6 (by decide +kernel)
private theorem leaf_adv320B0Span4p53_0_7_valid : leaf_adv320B0Span4p53_0_7.Valid model_adv320B0Span4p53_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p53_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_adv320B0Span4p53_0_7 (by decide +kernel)
private theorem leaf_adv320B0Span4p53_0_8_valid : leaf_adv320B0Span4p53_0_8.Valid model_adv320B0Span4p53_0 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p53_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true) leaf_adv320B0Span4p53_0_8 (by decide +kernel)
private theorem leaf_adv320B0Span4p53_0_9_valid : leaf_adv320B0Span4p53_0_9.Valid model_adv320B0Span4p53_0 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p53_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_adv320B0Span4p53_0_9 (by decide +kernel)

private theorem valid_adv320B0Span4p53_0 : tree_adv320B0Span4p53_0.Valid model_adv320B0Span4p53_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B0Span4p53_0_0_valid,leaf_adv320B0Span4p53_0_1_valid⟩,leaf_adv320B0Span4p53_0_2_valid⟩,leaf_adv320B0Span4p53_0_3_valid⟩,leaf_adv320B0Span4p53_0_4_valid⟩,leaf_adv320B0Span4p53_0_5_valid⟩,leaf_adv320B0Span4p53_0_6_valid⟩,leaf_adv320B0Span4p53_0_7_valid⟩,leaf_adv320B0Span4p53_0_8_valid⟩,leaf_adv320B0Span4p53_0_9_valid⟩

theorem middlePrimal_replay_adv320B0Span4p53_0 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(129/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span4p53_0.orders model_adv320B0Span4p53_0.signs := by
    simpa only [model_adv320B0Span4p53_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span4p53_0.orders model_adv320B0Span4p53_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span4p53_0.orders model_adv320B0Span4p53_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span4p53_0.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span4p53_0_0_valid
    · exact cap_adv320B0Span4p53_0_1_valid
    · exact cap_adv320B0Span4p53_0_2_valid
    · exact cap_adv320B0Span4p53_0_3_valid
    · exact cap_adv320B0Span4p53_0_4_valid
    · exact cap_adv320B0Span4p53_0_5_valid
    · exact cap_adv320B0Span4p53_0_6_valid
    · exact cap_adv320B0Span4p53_0_7_valid
    · exact cap_adv320B0Span4p53_0_8_valid
  have hExtra : model_adv320B0Span4p53_0.extra.eval (chartPoint p X)≤model_adv320B0Span4p53_0.extra.bound := by
    simp only [model_adv320B0Span4p53_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span4p53_0.signs i (model_adv320B0Span4p53_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span4p53_0 p (16/5 : ℝ) (129/40:ℚ) (129/89:ℚ) supportGridAdverse375BLower320B0Span4N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span4N64,support_adv320B0Span4p53_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span4p53_0 valid_adv320B0Span4p53_0
private def cap_adv320B0Span4p53_1_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(1474207/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p53_1_1_valid : cap_adv320B0Span4p53_1_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p53_1_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p53_1_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4872823010887/5000000000000:ℚ),(5824183/50000000:ℚ),(1462393/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p53_1_3_valid : cap_adv320B0Span4p53_1_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p53_1_3) (p:=(16/5:ℚ)) (caps:=![⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p53_1_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4872823010887/5000000000000:ℚ),(1627757/25000000:ℚ),(5824183/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p53_1_4_valid : cap_adv320B0Span4p53_1_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p53_1_4) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p53_1_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(10452569/25000000:ℚ),(3066149/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p53_1_5_valid : cap_adv320B0Span4p53_1_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p53_1_5) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p53_1_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(4595667/20000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p53_1_6_valid : cap_adv320B0Span4p53_1_6.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p53_1_6) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p53_1_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(24185781/100000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p53_1_8_valid : cap_adv320B0Span4p53_1_8.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p53_1_8) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span4p53_1 : ChartReplay 64 50 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span4N64 (by decide) (129/89:ℚ) 15413736908835572052311790011025380375668854011405327846115026107320756271001052125880071078127435603928257547256097933495797541591183979442433172051139226383850407931893162997868962148196670228309915187740964210331478509235818873478061091457588590088178370600128738285710745573908501505386078701692861279975704734156306974986386348548131004211609283501000609417762743063840448670208418349113897793483716125326237178428197140372682733804452242639303098773950490118097990788406682380466705251980719645818714085481399192843957756083826079816283338655717258825772454055969315232875792804922138519640958166577630580273818271237062601049900093287207548309025830654326725282283466046597828727454454940873133083818722203382148401136428977633568717361072653602320307611768427162025009109672016862333023196321071839503018211351855552460660643201073167245525895732663911277691230378868536369507813598545164335929643541588315698923623058907432357558045918476768495360230272629496095567177839161060518060832834254685660788290453079998603335886385744656137944591382118278868962583747662945515940767015046469940643132210542969912016162187317439594852240002531042982929181048592512450691551311124891006598180861967425252956409630610653226422793369027066496363246413586275420844349304673180749679060951225827034 j.val
  caps := ![cap_adv320B0Span4p53_0_0,cap_adv320B0Span4p53_1_1,cap_adv320B0Span4p53_0_1,cap_adv320B0Span4p53_1_3,cap_adv320B0Span4p53_1_4,cap_adv320B0Span4p53_1_5,cap_adv320B0Span4p53_1_6,cap_adv320B0Span4p53_0_8,cap_adv320B0Span4p53_1_8]
  extra := asRow 0 0

private def leaf_adv320B0Span4p53_1_0 : ReplayLeaf 50 9 := (decodeReplayLeaf 16 3453758374874841849348446392103314540106564616035989629872581772634685639058820978476103539584290110788256354149643954617961218235320591571571250458971022680513344198829502291984645028245613743053392040439337416578514155156370055070791369852301442 (-248620348558977993/62500000000000000:ℚ) true)
private def leaf_adv320B0Span4p53_1_1 : ReplayLeaf 50 9 := (decodeReplayLeaf 16 3422585798105099432920261096105697689344203904039478124847857744503710019177029550266672376914918341822651277107163570980971600468877534153751514434136730082106258821065501583011909055058731874634709665046023909335972159403996257786616052997025922 (-4927527540837644493/1250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p53_1_2 : ReplayLeaf 50 9 := (decodeReplayLeaf 16 3387908059732828980220759858251938784211566785892901445362157237890037216112015054315720773018958196565219036845930512645913511167065100047027435919472685769353846579725991207904665143739295017639764129529696966416944285912009441121579540229324930 (-487760171144153439/125000000000000000:ℚ) true)
private def leaf_adv320B0Span4p53_1_3 : ReplayLeaf 50 9 := (decodeReplayLeaf 16 3382364230858242810868958866438495939673294093871070788897803066917068550042392477458095601104750738958634042275130342383403458873743523198343259773855334701442360286242933189745032711037558456895015309559783982394328601277716983136792817767977090 (-121740503105090091/31250000000000000:ℚ) true)
private def leaf_adv320B0Span4p53_1_4 : ReplayLeaf 50 9 := (decodeReplayLeaf 16 3191596349160982334693551211312063901779268363630859800655779406490055223604509731258747459908848759775337887873631316955872655656880407469110391119484686828188507496887039114842069957905062890448160700122808199836181708348677471159524947362762880 (-918993984287894019/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p53_1_5 : ReplayLeaf 50 9 := (decodeReplayLeaf 16 3028009299905855971378387046944812153508977563770090931074663700344754141995603931052263751343620216032599890501035952503700684835585535238722699876497470542917477432570608669238071925011447957654926305168487623017139006047439331337778009398448258 (-21797260712525163/6250000000000000:ℚ) true)
private def leaf_adv320B0Span4p53_1_6 : ReplayLeaf 50 9 := (decodeReplayLeaf 16 3329837051350956580500342410926647939117428693398279168838590605824668178269633252009298155061610322176388222703568796379079709274341545446027848991569048841958356155246786742457487280676414892435764690482978018325065349036788676457638704460800263 (-958799262306554155623/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p53_1_7 : ReplayLeaf 50 9 := (decodeReplayLeaf 16 3419553258072433713519593166520967582631030828079696226187438665422875545336606330158167795045984217863120730878971315393449901817751451955804351329392451747252962169935973661140001148921088367470408120902809609012600683625726483400275248730914944 (-492316148138664129/125000000000000000:ℚ) true)
private def leaf_adv320B0Span4p53_1_8 : ReplayLeaf 50 9 := (decodeReplayLeaf 16 3444751346004178327994469811497032356258048780958124505378603179900874289640997323540106242382998694979293020619650771416728983571933715075911596492920155735030013010534401966895584407051464240747123317253158936069225166859785697391494526977192064 (-123985985777447451/31250000000000000:ℚ) true)
private def leaf_adv320B0Span4p53_1_9 : ReplayLeaf 50 9 := (decodeReplayLeaf 16 3453299974929512862120751337047438797871239415043905923973195419560662836171963881005046031067761335946728694935037634507285463425413098635820380333288231522087846807770979829386769924675245710238811298191379505800139734993716934167463627691524224 (-994349403041127591/250000000000000000:ℚ) true)

private def tree_adv320B0Span4p53_1 : ChartTree 50 9 :=
  .split 1 true
    (.split 2 true
      (.split 2 false
        (.split 1 false
          (.split 0 true
            (.split 0 false
              (.split 1 true
                (.split 2 true
                  (.split 2 false
                    (.leaf leaf_adv320B0Span4p53_1_0)
                    (.leaf leaf_adv320B0Span4p53_1_1))
                  (.leaf leaf_adv320B0Span4p53_1_2))
                (.leaf leaf_adv320B0Span4p53_1_3))
              (.leaf leaf_adv320B0Span4p53_1_4))
            (.leaf leaf_adv320B0Span4p53_1_5))
          (.leaf leaf_adv320B0Span4p53_1_6))
        (.leaf leaf_adv320B0Span4p53_1_7))
      (.leaf leaf_adv320B0Span4p53_1_8))
    (.leaf leaf_adv320B0Span4p53_1_9)

private theorem support_adv320B0Span4p53_1 : ∀ j, ((model_adv320B0Span4p53_1.support j).witness).Valid supportGridAdverse375BLower320B0Span4N64 (129/89:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span4p53_1_0_valid : leaf_adv320B0Span4p53_1_0.Valid model_adv320B0Span4p53_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p53_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false) leaf_adv320B0Span4p53_1_0 (by decide +kernel)
private theorem leaf_adv320B0Span4p53_1_1_valid : leaf_adv320B0Span4p53_1_1.Valid model_adv320B0Span4p53_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p53_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false true) leaf_adv320B0Span4p53_1_1 (by decide +kernel)
private theorem leaf_adv320B0Span4p53_1_2_valid : leaf_adv320B0Span4p53_1_2.Valid model_adv320B0Span4p53_1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p53_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_adv320B0Span4p53_1_2 (by decide +kernel)
private theorem leaf_adv320B0Span4p53_1_3_valid : leaf_adv320B0Span4p53_1_3.Valid model_adv320B0Span4p53_1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p53_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true) leaf_adv320B0Span4p53_1_3 (by decide +kernel)
private theorem leaf_adv320B0Span4p53_1_4_valid : leaf_adv320B0Span4p53_1_4.Valid model_adv320B0Span4p53_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p53_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv320B0Span4p53_1_4 (by decide +kernel)
private theorem leaf_adv320B0Span4p53_1_5_valid : leaf_adv320B0Span4p53_1_5.Valid model_adv320B0Span4p53_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p53_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_adv320B0Span4p53_1_5 (by decide +kernel)
private theorem leaf_adv320B0Span4p53_1_6_valid : leaf_adv320B0Span4p53_1_6.Valid model_adv320B0Span4p53_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p53_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_adv320B0Span4p53_1_6 (by decide +kernel)
private theorem leaf_adv320B0Span4p53_1_7_valid : leaf_adv320B0Span4p53_1_7.Valid model_adv320B0Span4p53_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p53_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false true) leaf_adv320B0Span4p53_1_7 (by decide +kernel)
private theorem leaf_adv320B0Span4p53_1_8_valid : leaf_adv320B0Span4p53_1_8.Valid model_adv320B0Span4p53_1 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p53_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) leaf_adv320B0Span4p53_1_8 (by decide +kernel)
private theorem leaf_adv320B0Span4p53_1_9_valid : leaf_adv320B0Span4p53_1_9.Valid model_adv320B0Span4p53_1 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p53_1) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv320B0Span4p53_1_9 (by decide +kernel)

private theorem valid_adv320B0Span4p53_1 : tree_adv320B0Span4p53_1.Valid model_adv320B0Span4p53_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B0Span4p53_1_0_valid,leaf_adv320B0Span4p53_1_1_valid⟩,leaf_adv320B0Span4p53_1_2_valid⟩,leaf_adv320B0Span4p53_1_3_valid⟩,leaf_adv320B0Span4p53_1_4_valid⟩,leaf_adv320B0Span4p53_1_5_valid⟩,leaf_adv320B0Span4p53_1_6_valid⟩,leaf_adv320B0Span4p53_1_7_valid⟩,leaf_adv320B0Span4p53_1_8_valid⟩,leaf_adv320B0Span4p53_1_9_valid⟩

theorem middlePrimal_replay_adv320B0Span4p53_1 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(129/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span4p53_1.orders model_adv320B0Span4p53_1.signs := by
    simpa only [model_adv320B0Span4p53_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span4p53_1.orders model_adv320B0Span4p53_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span4p53_1.orders model_adv320B0Span4p53_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span4p53_1.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span4p53_0_0_valid
    · exact cap_adv320B0Span4p53_1_1_valid
    · exact cap_adv320B0Span4p53_0_1_valid
    · exact cap_adv320B0Span4p53_1_3_valid
    · exact cap_adv320B0Span4p53_1_4_valid
    · exact cap_adv320B0Span4p53_1_5_valid
    · exact cap_adv320B0Span4p53_1_6_valid
    · exact cap_adv320B0Span4p53_0_8_valid
    · exact cap_adv320B0Span4p53_1_8_valid
  have hExtra : model_adv320B0Span4p53_1.extra.eval (chartPoint p X)≤model_adv320B0Span4p53_1.extra.bound := by
    simp only [model_adv320B0Span4p53_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span4p53_1.signs i (model_adv320B0Span4p53_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span4p53_1 p (16/5 : ℝ) (129/40:ℚ) (129/89:ℚ) supportGridAdverse375BLower320B0Span4N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span4N64,support_adv320B0Span4p53_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span4p53_1 valid_adv320B0Span4p53_1
private def model_adv320B0Span4p53_2 : ChartReplay 64 53 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span4N64 (by decide) (129/89:ℚ) 6922840192679637910224893091509812443693773167148963088988758268143144819268072121295189698725382113601320171768605729242244668569590368141690751813614930613369829046355713062880696506224298253884636864838541067983732558429199115721657269512535078049208185136751612459380897860235929517880917128472809132089653183359931396570313188828277288435603076479481504873911167750586681786517632035806370521423221286531483707975124941691161321310865249155383832754998431992191138030307755873485360164391203507218001847971882541406914863070851273664724284266356631383343158026182787741362639938431530215687376809378133005547283815979505007850358649089296060163335604260913383860843888186718380918267903518864231362244210337207683479793787050727648816961154161276273216387182034428435868370214159121631385092217914390083232561797967831141708787654922515137864448230501201271494326960663811449333213161891441965436333343884790140360304036799021398326619539382997031996938198095059570000341568941735033610233308764554706692759489126422319802756471278073317783267531999829806684064053743787982165173706011013761086331157753719605559758051000697125557406060018583032309081837049102961792313027976969685672155330758784964671081358849700526123091839515704512554276597969112475536359336060698476231751488073645037158995595123107908035119796408022339916225264118542396740739307827886401940019 j.val
  caps := ![cap_adv320B0Span4p53_0_0,cap_adv320B0Span4p53_0_1,cap_adv320B0Span4p53_1_3,cap_adv320B0Span4p53_1_1,cap_adv320B0Span4p53_1_4,cap_adv320B0Span4p53_1_5,cap_adv320B0Span4p53_1_6,cap_adv320B0Span4p53_0_8,cap_adv320B0Span4p53_1_8]
  extra := asRow 0 0

private def leaf_adv320B0Span4p53_2_0 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 3453287107745412204135128903948864360567615481581739106798181097006007284745746677844561783445309244855572031251720303528974871792930551933162365677525055456951134064051313525371829180898157343482061821524069620738402323948350563702431427491721344 (-497172843151408461/125000000000000000:ℚ) true)
private def leaf_adv320B0Span4p53_2_1 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 3417133315818856672623501203300136868572098365988128333742179509188744730372373693189082788213045232934746975612348772329806567994901255010759347860484596645524222982414733378617410892325293393868270699274817849511521440452970717848428974480355456 (-491967747214025589/125000000000000000:ℚ) true)
private def leaf_adv320B0Span4p53_2_2 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 3424613473572116409721347309746963682755360074855823412626063541353252758130564407515646568136983434873185710714223034843137608129504463101990652734467151707679964232554043127337455301242334238087226142537248407956338652441310696485102835066568834 (-493044666863944976031/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p53_2_3 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 3374035099423634406223828868570807343418502410293324626971930329241860102900009249910977114465938703009383570693895287706659784813304202477422141670801778788203317248863766292628050175762860098722427001785858382654875918829361272072500905161203840 (-242881430542896939/62500000000000000:ℚ) true)
private def leaf_adv320B0Span4p53_2_4 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 3407280881696443473338867404596775626109845740765755159152351510294240149874020164971066475639445812062559197612387114580688072473420608693195483025040455258018346890815427489157363379844343529327726828384976270514667111435948677745853490591957122 (-122637320351739807/31250000000000000:ℚ) true)
private def leaf_adv320B0Span4p53_2_5 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 3178008811125832331215391854564167959506524135094308540433248704501067804252141639277199823187165401587217950531514046572282492170672613677702311468915950050959197663396950218061082456896928185389976065551289953366914909759577372098287114462789760 (-18301631519903301/5000000000000000:ℚ) true)
private def leaf_adv320B0Span4p53_2_6 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 3022118942656210833681758851795196123711127291756337353885068544784413224806630051982072972311770244808574354154011896833001839185580202843708763679314493319559441332939745096007516769419012994181867067842980520683847575875194314943977772828696706 (-435097171757730093/125000000000000000:ℚ) true)
private def leaf_adv320B0Span4p53_2_7 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 3356532004335157915414299409172633299842389536251016345809431764070017131711137441842629211003257274732243207057194977917856240283620746474940277414846295076395079299565174629826583761070988472425947040986794451740138375318798034853029269049000199 (-483242927764956638823/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p53_2_8 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 3405638674766895449075907529402710742520865170980802831067485847475636643730804500203491936067798343573128239445060990914763752532422580549839282759519985265692876104894964876790942012043960100560827031298859360660185730429615786154288324662419719 (-980625712572593721333/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p53_2_9 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 3397963243169091798203145385252786777040466256847838369476591233105517502100201892921249864124381283745545497784568160498538198268495361041682332696755638179064463841719835355574453901533546878674924503369261632946040149276993232238780926113485063 (-1223019531901947/312500000000000:ℚ) true)
private def leaf_adv320B0Span4p53_2_10 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 3447104712301151397773905851457858120027359190196758630091798987811897887916732203147718880685786612710425772745898370069516588417611607613380211840232546030807051922548407604410113252374279392748990013898892075328160043588305593520242917854294146 (-397026209434994878851/100000000000000000000:ℚ) true)

private def tree_adv320B0Span4p53_2 : ChartTree 53 9 :=
  .split 2 true
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.split 0 true
            (.split 0 false
              (.split 2 true
                (.split 1 true
                  (.split 2 false
                    (.split 1 false
                      (.leaf leaf_adv320B0Span4p53_2_0)
                      (.leaf leaf_adv320B0Span4p53_2_1))
                    (.leaf leaf_adv320B0Span4p53_2_2))
                  (.leaf leaf_adv320B0Span4p53_2_3))
                (.leaf leaf_adv320B0Span4p53_2_4))
              (.leaf leaf_adv320B0Span4p53_2_5))
            (.leaf leaf_adv320B0Span4p53_2_6))
          (.leaf leaf_adv320B0Span4p53_2_7))
        (.leaf leaf_adv320B0Span4p53_2_8))
      (.leaf leaf_adv320B0Span4p53_2_9))
    (.leaf leaf_adv320B0Span4p53_2_10)

private theorem support_adv320B0Span4p53_2 : ∀ j, ((model_adv320B0Span4p53_2.support j).witness).Valid supportGridAdverse375BLower320B0Span4N64 (129/89:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span4p53_2_0_valid : leaf_adv320B0Span4p53_2_0.Valid model_adv320B0Span4p53_2 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p53_2) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false) leaf_adv320B0Span4p53_2_0 (by decide +kernel)
private theorem leaf_adv320B0Span4p53_2_1_valid : leaf_adv320B0Span4p53_2_1.Valid model_adv320B0Span4p53_2 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p53_2) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv320B0Span4p53_2_1 (by decide +kernel)
private theorem leaf_adv320B0Span4p53_2_2_valid : leaf_adv320B0Span4p53_2_2.Valid model_adv320B0Span4p53_2 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p53_2) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv320B0Span4p53_2_2 (by decide +kernel)
private theorem leaf_adv320B0Span4p53_2_3_valid : leaf_adv320B0Span4p53_2_3.Valid model_adv320B0Span4p53_2 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p53_2) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_adv320B0Span4p53_2_3 (by decide +kernel)
private theorem leaf_adv320B0Span4p53_2_4_valid : leaf_adv320B0Span4p53_2_4.Valid model_adv320B0Span4p53_2 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p53_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true true) leaf_adv320B0Span4p53_2_4 (by decide +kernel)
private theorem leaf_adv320B0Span4p53_2_5_valid : leaf_adv320B0Span4p53_2_5.Valid model_adv320B0Span4p53_2 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p53_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv320B0Span4p53_2_5 (by decide +kernel)
private theorem leaf_adv320B0Span4p53_2_6_valid : leaf_adv320B0Span4p53_2_6.Valid model_adv320B0Span4p53_2 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p53_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_adv320B0Span4p53_2_6 (by decide +kernel)
private theorem leaf_adv320B0Span4p53_2_7_valid : leaf_adv320B0Span4p53_2_7.Valid model_adv320B0Span4p53_2 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p53_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv320B0Span4p53_2_7 (by decide +kernel)
private theorem leaf_adv320B0Span4p53_2_8_valid : leaf_adv320B0Span4p53_2_8.Valid model_adv320B0Span4p53_2 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p53_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv320B0Span4p53_2_8 (by decide +kernel)
private theorem leaf_adv320B0Span4p53_2_9_valid : leaf_adv320B0Span4p53_2_9.Valid model_adv320B0Span4p53_2 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p53_2) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) leaf_adv320B0Span4p53_2_9 (by decide +kernel)
private theorem leaf_adv320B0Span4p53_2_10_valid : leaf_adv320B0Span4p53_2_10.Valid model_adv320B0Span4p53_2 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p53_2) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv320B0Span4p53_2_10 (by decide +kernel)

private theorem valid_adv320B0Span4p53_2 : tree_adv320B0Span4p53_2.Valid model_adv320B0Span4p53_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B0Span4p53_2_0_valid,leaf_adv320B0Span4p53_2_1_valid⟩,leaf_adv320B0Span4p53_2_2_valid⟩,leaf_adv320B0Span4p53_2_3_valid⟩,leaf_adv320B0Span4p53_2_4_valid⟩,leaf_adv320B0Span4p53_2_5_valid⟩,leaf_adv320B0Span4p53_2_6_valid⟩,leaf_adv320B0Span4p53_2_7_valid⟩,leaf_adv320B0Span4p53_2_8_valid⟩,leaf_adv320B0Span4p53_2_9_valid⟩,leaf_adv320B0Span4p53_2_10_valid⟩

theorem middlePrimal_replay_adv320B0Span4p53_2 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(129/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span4p53_2.orders model_adv320B0Span4p53_2.signs := by
    simpa only [model_adv320B0Span4p53_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span4p53_2.orders model_adv320B0Span4p53_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span4p53_2.orders model_adv320B0Span4p53_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span4p53_2.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span4p53_0_0_valid
    · exact cap_adv320B0Span4p53_0_1_valid
    · exact cap_adv320B0Span4p53_1_3_valid
    · exact cap_adv320B0Span4p53_1_1_valid
    · exact cap_adv320B0Span4p53_1_4_valid
    · exact cap_adv320B0Span4p53_1_5_valid
    · exact cap_adv320B0Span4p53_1_6_valid
    · exact cap_adv320B0Span4p53_0_8_valid
    · exact cap_adv320B0Span4p53_1_8_valid
  have hExtra : model_adv320B0Span4p53_2.extra.eval (chartPoint p X)≤model_adv320B0Span4p53_2.extra.bound := by
    simp only [model_adv320B0Span4p53_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span4p53_2.signs i (model_adv320B0Span4p53_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span4p53_2 p (16/5 : ℝ) (129/40:ℚ) (129/89:ℚ) supportGridAdverse375BLower320B0Span4N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span4N64,support_adv320B0Span4p53_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span4p53_2 valid_adv320B0Span4p53_2
private def model_adv320B0Span4p53_3 : ChartReplay 64 20 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span4N64 (by decide) (129/89:ℚ) 7740496875533191735434024491039781043641032905242241733087812685674880388517586273099195710188690991763608928433147039832638681414806149823734182194854638967221916521894467468139875875103901180755488708553263340242390964813061375464421292333157655013204559814428887093895827109916035378668544186004198229305138619503344496147157982495282435440240184121960697112884686697373752681506897510465156516413613985502835908857439669879417379376041536899337417338688011576928016835645931173227251223324665652764911089946433690 j.val
  caps := ![cap_adv320B0Span4p53_0_0,cap_adv320B0Span4p53_1_5,cap_adv320B0Span4p53_1_6,cap_adv320B0Span4p53_0_8]
  extra := asRow 0 0

private def leaf_adv320B0Span4p53_3_0 : ReplayLeaf 20 4 := (decodeReplayLeaf 16 3451390135780051992852595843289160382703256396907039366641230111947165751437619800369463005387766163283352767291937058670578150144849153043595819608148600777990219474751059772843706105876363932232551079149933857664988678187480746131813454422671490 (-496899738985208709/125000000000000000:ℚ) true)
private def leaf_adv320B0Span4p53_3_1 : ReplayLeaf 20 4 := (decodeReplayLeaf 16 3077192470175052275968010848022368661759913248125238267506244059954474891247688806295620092371356543451833048753504706289740456292508597389062109002594203578685912449322415048639883081278127430558378924880334111565716121842622525837402837671407744 (-221513082869740281/62500000000000000:ℚ) true)
private def leaf_adv320B0Span4p53_3_2 : ReplayLeaf 20 4 := (decodeReplayLeaf 16 2939410584681308992327787367092430732915916101484459507435543293389467880356375930694344256279978825240564775257182554614921815073771251302301347474769348796713558906741763128564651784207442079913287348031266793289356870624687934250916312071303298 (-846379170208125399/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p53_3_3 : ReplayLeaf 20 4 := (decodeReplayLeaf 16 3331000645916426004873302328779408247441685200801367827486005176200249816571634599451171091494538985460588984184080579738167692921702950086101806508862398574359568842322022687739377249098172402844237135692618772204575926487560906645273369832280192 (-959134304237582979/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p53_3_4 : ReplayLeaf 20 4 := (decodeReplayLeaf 16 3183591319693515456740410530795945550594669014819433830065546169553053984100006454972523927285104587481654744749591382610416784502092157900997624780671123374797575032385588230978950461840726920810655908473042880725566692899661543397982275784376450 (-1833378023484254133633/500000000000000000000:ℚ) true)

private def tree_adv320B0Span4p53_3 : ChartTree 20 4 :=
  .split 1 true
    (.split 1 false
      (.split 0 true
        (.split 0 false
          (.leaf leaf_adv320B0Span4p53_3_0)
          (.leaf leaf_adv320B0Span4p53_3_1))
        (.leaf leaf_adv320B0Span4p53_3_2))
      (.leaf leaf_adv320B0Span4p53_3_3))
    (.leaf leaf_adv320B0Span4p53_3_4)

private theorem support_adv320B0Span4p53_3 : ∀ j, ((model_adv320B0Span4p53_3.support j).witness).Valid supportGridAdverse375BLower320B0Span4N64 (129/89:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span4p53_3_0_valid : leaf_adv320B0Span4p53_3_0.Valid model_adv320B0Span4p53_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p53_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false) leaf_adv320B0Span4p53_3_0 (by decide +kernel)
private theorem leaf_adv320B0Span4p53_3_1_valid : leaf_adv320B0Span4p53_3_1.Valid model_adv320B0Span4p53_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p53_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv320B0Span4p53_3_1 (by decide +kernel)
private theorem leaf_adv320B0Span4p53_3_2_valid : leaf_adv320B0Span4p53_3_2.Valid model_adv320B0Span4p53_3 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p53_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true true) leaf_adv320B0Span4p53_3_2 (by decide +kernel)
private theorem leaf_adv320B0Span4p53_3_3_valid : leaf_adv320B0Span4p53_3_3.Valid model_adv320B0Span4p53_3 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p53_3) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv320B0Span4p53_3_3 (by decide +kernel)
private theorem leaf_adv320B0Span4p53_3_4_valid : leaf_adv320B0Span4p53_3_4.Valid model_adv320B0Span4p53_3 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p53_3) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv320B0Span4p53_3_4 (by decide +kernel)

private theorem valid_adv320B0Span4p53_3 : tree_adv320B0Span4p53_3.Valid model_adv320B0Span4p53_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B0Span4p53_3_0_valid,leaf_adv320B0Span4p53_3_1_valid⟩,leaf_adv320B0Span4p53_3_2_valid⟩,leaf_adv320B0Span4p53_3_3_valid⟩,leaf_adv320B0Span4p53_3_4_valid⟩

theorem middlePrimal_replay_adv320B0Span4p53_3 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(129/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span4p53_3.orders model_adv320B0Span4p53_3.signs := by
    simpa only [model_adv320B0Span4p53_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span4p53_3.orders model_adv320B0Span4p53_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span4p53_3.orders model_adv320B0Span4p53_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span4p53_3.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span4p53_0_0_valid
    · exact cap_adv320B0Span4p53_1_5_valid
    · exact cap_adv320B0Span4p53_1_6_valid
    · exact cap_adv320B0Span4p53_0_8_valid
  have hExtra : model_adv320B0Span4p53_3.extra.eval (chartPoint p X)≤model_adv320B0Span4p53_3.extra.bound := by
    simp only [model_adv320B0Span4p53_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span4p53_3.signs i (model_adv320B0Span4p53_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span4p53_3 p (16/5 : ℝ) (129/40:ℚ) (129/89:ℚ) supportGridAdverse375BLower320B0Span4N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span4N64,support_adv320B0Span4p53_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span4p53_3 valid_adv320B0Span4p53_3
private def model_adv320B0Span4p53_4 : ChartReplay 64 21 6 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span4N64 (by decide) (129/89:ℚ) 647526425592155117321876047346733343442567689372807018840306119546376584518156891629689164125516674432516819788520370414177625609189073966569700341547666805480771570964741518103217888311301833062523062493798460423855835215165078083880200206784303554061656221761573737973956052789693440723231452447022505915585993996668113982006944889556297079555391914561587925037328071490066367036648481036381593653325636907364265772240126845466448803932203819631788409198556964107866788649278601558172258955644653734218517384715696971062568424599773534397544 j.val
  caps := ![cap_adv320B0Span4p53_0_0,cap_adv320B0Span4p53_1_5,cap_adv320B0Span4p53_1_6,cap_adv320B0Span4p53_0_8,cap_adv320B0Span4p53_0_5,cap_adv320B0Span4p53_0_6]
  extra := asRow 0 0

private def leaf_adv320B0Span4p53_4_0 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 3452175528901906170098666178659768575652138158393374381372359279970482667364657652102838960275687575892220041584953183845030359583365943972322362731150107123479788170239923209147611604445510225958748663311977389503103649849879556338620380706898050 (-994025625841034853/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p53_4_1 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 3084985633902686761826802613084911501265378566339379083584794203684646882370998556808358958743520342891272088117552150260548780248767026219879725528777050627734110368905630143860422013680384353118004367207407381270151415871631786568373470367285376 (-8882963227246323/2500000000000000:ℚ) true)
private def leaf_adv320B0Span4p53_4_2 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 2924274087730945844862936171851316674565719425250336526552945749286144859544020895972807980259895693536714001549627765972029923763480387429110136605440765324109238547591004470418793751686603327387672244863443645469368066024949593287382462294462594 (-26313148003007228541/7812500000000000000:ℚ) true)
private def leaf_adv320B0Span4p53_4_3 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 3129713554700395560799039394246880646624489592011442414324292380063059605248012227657795171262896638939328096681027005080649456003983586178143264250630456150099067965469322321568344319385048848699887815533255670719294180846294077878942094173012098 (-90117534736021317/25000000000000000:ℚ) true)
private def leaf_adv320B0Span4p53_4_4 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 3342246148069752152611329924238388683756075164592680237378989961175169282414397221393544783280877573470191655858583260639262256162318517340790432366751211230219246566468124606915383656671158653902520952808572469076722489259014435471593039780667522 (-240593085708943672587/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span4p53_4_5 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 3141052825806684438175710504059635185718655114136347049383004238274432165326726047071393016118113182738220787458652776106309692603180090687424252403151399664392873852815633366709744074116724638900683656327899392626181104712279325828443068638867586 (-1808880793267088726439/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p53_4_6 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 3268279947720325863921286492588532767655539692668276458797469649160346785372948754210589834127758052354755740045049723343216512355777411285801116461330388566143288165164154320797319464086619208222265570806942254767838144683469392528113707270860934 (-941074384955943459/250000000000000000:ℚ) true)

private def tree_adv320B0Span4p53_4 : ChartTree 21 6 :=
  .split 2 false
    (.split 1 true
      (.split 1 false
        (.split 2 true
          (.split 0 true
            (.split 0 false
              (.leaf leaf_adv320B0Span4p53_4_0)
              (.leaf leaf_adv320B0Span4p53_4_1))
            (.leaf leaf_adv320B0Span4p53_4_2))
          (.leaf leaf_adv320B0Span4p53_4_3))
        (.leaf leaf_adv320B0Span4p53_4_4))
      (.leaf leaf_adv320B0Span4p53_4_5))
    (.leaf leaf_adv320B0Span4p53_4_6)

private theorem support_adv320B0Span4p53_4 : ∀ j, ((model_adv320B0Span4p53_4.support j).witness).Valid supportGridAdverse375BLower320B0Span4N64 (129/89:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span4p53_4_0_valid : leaf_adv320B0Span4p53_4_0.Valid model_adv320B0Span4p53_4 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p53_4) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false) leaf_adv320B0Span4p53_4_0 (by decide +kernel)
private theorem leaf_adv320B0Span4p53_4_1_valid : leaf_adv320B0Span4p53_4_1.Valid model_adv320B0Span4p53_4 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p53_4) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false true) leaf_adv320B0Span4p53_4_1 (by decide +kernel)
private theorem leaf_adv320B0Span4p53_4_2_valid : leaf_adv320B0Span4p53_4_2.Valid model_adv320B0Span4p53_4 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p53_4) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true true) leaf_adv320B0Span4p53_4_2 (by decide +kernel)
private theorem leaf_adv320B0Span4p53_4_3_valid : leaf_adv320B0Span4p53_4_3.Valid model_adv320B0Span4p53_4 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p53_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true true) leaf_adv320B0Span4p53_4_3 (by decide +kernel)
private theorem leaf_adv320B0Span4p53_4_4_valid : leaf_adv320B0Span4p53_4_4.Valid model_adv320B0Span4p53_4 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p53_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false true) leaf_adv320B0Span4p53_4_4 (by decide +kernel)
private theorem leaf_adv320B0Span4p53_4_5_valid : leaf_adv320B0Span4p53_4_5.Valid model_adv320B0Span4p53_4 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p53_4) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) leaf_adv320B0Span4p53_4_5 (by decide +kernel)
private theorem leaf_adv320B0Span4p53_4_6_valid : leaf_adv320B0Span4p53_4_6.Valid model_adv320B0Span4p53_4 ((tailRatioRanges (1:ℚ)).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p53_4) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false true) leaf_adv320B0Span4p53_4_6 (by decide +kernel)

private theorem valid_adv320B0Span4p53_4 : tree_adv320B0Span4p53_4.Valid model_adv320B0Span4p53_4 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv320B0Span4p53_4_0_valid,leaf_adv320B0Span4p53_4_1_valid⟩,leaf_adv320B0Span4p53_4_2_valid⟩,leaf_adv320B0Span4p53_4_3_valid⟩,leaf_adv320B0Span4p53_4_4_valid⟩,leaf_adv320B0Span4p53_4_5_valid⟩,leaf_adv320B0Span4p53_4_6_valid⟩

theorem middlePrimal_replay_adv320B0Span4p53_4 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(129/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span4p53_4.orders model_adv320B0Span4p53_4.signs := by
    simpa only [model_adv320B0Span4p53_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span4p53_4.orders model_adv320B0Span4p53_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span4p53_4.orders model_adv320B0Span4p53_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span4p53_4.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span4p53_0_0_valid
    · exact cap_adv320B0Span4p53_1_5_valid
    · exact cap_adv320B0Span4p53_1_6_valid
    · exact cap_adv320B0Span4p53_0_8_valid
    · exact cap_adv320B0Span4p53_0_5_valid
    · exact cap_adv320B0Span4p53_0_6_valid
  have hExtra : model_adv320B0Span4p53_4.extra.eval (chartPoint p X)≤model_adv320B0Span4p53_4.extra.bound := by
    simp only [model_adv320B0Span4p53_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span4p53_4.signs i (model_adv320B0Span4p53_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span4p53_4 p (16/5 : ℝ) (129/40:ℚ) (129/89:ℚ) supportGridAdverse375BLower320B0Span4N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span4N64,support_adv320B0Span4p53_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span4p53_4 valid_adv320B0Span4p53_4
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (16/5 : ℝ)≤p) (hb : p≤(129/40 : ℝ))
    (i : Fin 5) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 5 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 5 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,true],![false,false,true]],![![true,true,true],![true,false,true],![true,true,false]],![![true,true,true],![true,false,true],![true,false,false]],![![true,true,true],![true,false,true],![false,true,false]],![![true,true,true],![true,false,true],![false,false,false]]]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span4p53_0 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span4p53_1 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span4p53_2 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span4p53_3 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span4p53_4 p ha hb X h

#print axioms solution
