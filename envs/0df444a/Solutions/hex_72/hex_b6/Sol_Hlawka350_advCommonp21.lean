-- Prove2me | solution 1 for Hlawka350.advCommonp21
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:32:40.406296+00:00
-- url     : https://prove2.me/submissions/f14a3cd8-a3e7-4bc8-ab78-525db3ac3983

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerCommonN64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10213671495644, 10213671495647), (10428541745022, 10428541745025), (10644599157107, 10644599157110),
  (10861832424766, 10861832424769), (11080230513726, 11080230513729), (11299782652114, 11299782652117), (11520478320552, 11520478320555),
  (11742307242755, 11742307242758), (11965259376601, 11965259376604), (12189324905660, 12189324905663), (12414494231127, 12414494231130),
  (12640757964154, 12640757964157), (12868106918549, 12868106918552), (13096532103819, 13096532103822), (13326024718541, 13326024718544),
  (13556576144034, 13556576144037), (13788177938327, 13788177938330), (14020821830387, 14020821830390), (14254499714620, 14254499714623),
  (14489203645595, 14489203645598), (14724925833011, 14724925833014), (14961658636872, 14961658636875), (15199394562870, 15199394562873),
  (15438126257964, 15438126257967), (15677846506131, 15677846506134), (15918548224307, 15918548224310), (16160224458477, 16160224458480),
  (16402868379934, 16402868379937), (16646473281675, 16646473281678), (16891032574952, 16891032574955), (17136539785939, 17136539785942),
  (17382988552544, 17382988552547), (17630372621331, 17630372621334), (17878685844562, 17878685844565), (18127922177347, 18127922177350),
  (18378075674903, 18378075674906), (18629140489904, 18629140489907), (18881110869939, 18881110869942), (19133981155050, 19133981155053),
  (19387745775362, 19387745775365), (19642399248796, 19642399248799), (19897936178861, 19897936178864), (20154351252519, 20154351252522),
  (20411639238128, 20411639238131), (20669794983452, 20669794983455), (20928813413733, 20928813413736), (21188689529835, 21188689529838),
  (21449418406444, 21449418406447), (21710995190325, 21710995190328), (21973415098640, 21973415098643), (22236673417317, 22236673417320),
  (22500765499472, 22500765499475), (22765686763875, 22765686763878), (23031432693473, 23031432693476), (23297998833953, 23297998833956),
  (23565380792347, 23565380792350), (23833574235686, 23833574235689), (24102574889689, 24102574889692), (24372378537491, 24372378537494),
  (24642981018414, 24642981018417), (24914378226768, 24914378226771), (25186566110689, 25186566110692), (25459540671016, 25459540671019),
  (25733297960187, 25733297960190)
]

def supportGridAdverse375BLowerCommonN64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerCommonN64[i.val]!⟩

theorem supportGridValidAdverse375BLowerCommonN64 : supportGridAdverse375BLowerCommonN64.Valid (15/11:ℚ) (15/11:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (7/2 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1095068271023/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1497244524377/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6095068271023/5000000000000 : ℝ) ^ (7/2 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6095068271023/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(7/2:ℚ)) ⟨6095068271023, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13687381066423/10000000000000 : ℝ) ^ (7/2 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13687381066423/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(7/2:ℚ)) ⟨13687381066423, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (7/2 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(127327/100000:ℚ),(52143/25000:ℚ),(730599/1000000:ℚ),(1095068271023/5000000000000:ℚ),(1497244524377/10000000000000:ℚ)⟩
private def cap_adv350Common_55_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_55_0_valid : cap_adv350Common_55_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_55_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_55_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_55_1_valid : cap_adv350Common_55_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_55_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_55_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_55_2_valid : cap_adv350Common_55_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_55_2) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_55_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_55_3_valid : cap_adv350Common_55_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_55_3) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_55_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_55_4_valid : cap_adv350Common_55_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_55_4) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_55_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_55_5_valid : cap_adv350Common_55_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_55_5) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_55_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_55_6_valid : cap_adv350Common_55_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_55_6) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_55 : ChartReplay 64 115 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 5045661938437308912693619916546980740257139238978719038857593480922397279364332161521741437745517397704575528691013222086929818304998243471634750434121158012398454202476845078912976588427582898846861122439593563227531142906117182742418061474363465551560209206565022623104697804455937685987434621296367375814056336178225660174902502131601839991964089108715596452219497952689732570105067528143029231472275334130461344932372040656534255133623002967387234436715014566178343719201326496817511334629889796034417815250524514270381931016165968057977310446321874589321319509698032752658419490944694543016542330532906941878703751161277309783444127620114887607412511886306638603335180018644880762333307254353135598636702540339940052484200682186320381662710573694314068615434204456134775397195638079657140254648932433645881022623669262306243987932960155838280505108470331588929981862221478869527004909642932223519550960177846804609884620427701164985955195182957416016472515462276134300188730750385161748820474108630517700806457999285455856604054160780376853446099922579227311063810551921744708879555363153923079641772886481033099449449536474515961831341456285694242399562718881471514563674225184041446378147028736916346052273300164164439743677322707297147255157361935727196601161102937218123658688306175489163342242175962076020953656391017218289909908292250370551012485570703364251089414705654475447968466815687925622333442987834098288382680203824541254049372202661887078524172962434544247734403906117733273590871267410932374936520906932811098992010649451701119119067729045653709474806125279736801213361139063333478160279149124225069830685579873556827594576279748384087905546679553713532413220244710423611247107344602869423308739922211889171908089195933320940389389519504561624282588037635731666089624894873806480169037627903277096260674505348501916707748169655704655594510167968192275340464654286165206490592286756659911617123496750840081978334344045257142626086299099361387052050725363931849238825338958861020153017358636195586385728972336004402607662049775215281583989085783710142843017122706731068339714821079012025443007149525417723292905553765410500659651957322844971293480667086232720393588588982498518952846702508643294889859745581093010503532195742728759750404420126178802664646990246904959728756209375400139367390708273465310043944829155642114485729018462346693283592209270892436716986912836778798259349819924333817852344439491520934348313269533865016404883428561208280703247699549005428125425218311266599976758132694149989409851758207066653667081072898565455296159257626780674272908362212250055536295204335715167671789596313534297670353712684590040875898186470154736315504615905716296854276538398358756985513577933378378013902616426767820723556705025188959643580510836975991799466316396303613648147095228058416880797888858976909791158829574690158580115474798601786261579424752693469228687792300562707553151461237804665149449455271538132234913795759224529210348780196486963911824 j.val
  caps := ![cap_adv350Common_55_0,cap_adv350Common_55_1,cap_adv350Common_55_2,cap_adv350Common_55_3,cap_adv350Common_55_4,cap_adv350Common_55_5,cap_adv350Common_55_6]
  extra := asRow 0 0

private def leaf_adv350Common_55_0 : ReplayLeaf 115 7 := (decodeReplayLeaf 16 119768922442115175360664177893316302995078946467256700544055503262604042157018328994304330718228593315249012174899498492049090338921225591588373032443328632131044142838356158450858962907679615158098297774426570589893876123243658189074788637298944 (-1128404112879453540591/250000000000000000000:ℚ) true)
private def leaf_adv350Common_55_1 : ReplayLeaf 115 7 := (decodeReplayLeaf 16 2003286918431256736312084753022155240700410392948674670964382528137348015187301178798483160924920925259591428622663505763168094372769821180093421827114122517467986700924212993517148787700643250835825849860820333265409793081436786709634874788237442 (-2318335575414051471789/500000000000000000000:ℚ) true)
private def leaf_adv350Common_55_2 : ReplayLeaf 115 7 := (decodeReplayLeaf 16 2683134123581720619585964378297925559810405397755845586349409699373653712250570829579382058458220244955137174436473212145991580089583755674904858653432619177353170049717831698217054970666672658037444098708590904482655376996230879718299052681560322 (-288184036608541124697/62500000000000000000:ℚ) true)
private def leaf_adv350Common_55_3 : ReplayLeaf 115 7 := (decodeReplayLeaf 16 2617674694738903795373301591891745012195405262595801335740951198339671266145346555917641668780491069077275911561526954261515487227003922650218230965190205833263775703886891155572287344758277631608870772953992407399963354854051285586263895224451330 (-570795300471102967323/125000000000000000000:ℚ) true)
private def leaf_adv350Common_55_4 : ReplayLeaf 115 7 := (decodeReplayLeaf 16 1136807563347800536611282408512121726604405349591854563690762215525122208547124040389321655073439402660696574622404099247005809488878270660732915330468360796671703306235765686985903529594094404882959961115861383036389114627003901073930588908937345 (-1156370358730381226043/250000000000000000000:ℚ) true)
private def leaf_adv350Common_55_5 : ReplayLeaf 115 7 := (decodeReplayLeaf 15 32535926037649272517807880139729515191354725861296014246910783033720407423244916755463989266082140573579535699614328383315822542899085457818961302356038202871447614134313240276333635767157972268282480360609520458196411466345840898 (-144951159838115734101/31250000000000000000:ℚ) true)
private def leaf_adv350Common_55_6 : ReplayLeaf 115 7 := (decodeReplayLeaf 16 352592908857077686532533449138658047095576651741175371551362527606410388251150319729875267726272402707268797885097814107936396955321952815836980854424432640708638071989068421286175103426216760153087417863487973876884004031980539971612286249070721 (-225283508615636151933/50000000000000000000:ℚ) true)
private def leaf_adv350Common_55_7 : ReplayLeaf 115 7 := (decodeReplayLeaf 16 1463475361605918248427222832194546119888917887410844944400462306103787205276851250623376164191717530797559506782386410079784999652722777999932217867629769188005976947519381140779583212635714856935250841380130216491459512649277528541492431509115009 (-279466215878743731/62500000000000000:ℚ) true)
private def leaf_adv350Common_55_8 : ReplayLeaf 115 7 := (decodeReplayLeaf 16 829481565158026091363354754489681322585182743228433291963827510668161876327110215736330527030504428604074014120105457197179399740391395085616292631752184534909107258058202465867879039713677217884647425988607102861467698795641985133878287094927489 (-1126870745910303007587/250000000000000000000:ℚ) true)
private def leaf_adv350Common_55_9 : ReplayLeaf 115 7 := (decodeReplayLeaf 16 2271956483433773999373889827981117806868325889890169458405069516768318860622593356063095592280808392034965300825602054789271198780854746829606543106882573354697771144953453147611370951802752183439306266418185020194498627027260252842649638833746182 (-2303322151363457823831/500000000000000000000:ℚ) true)
private def leaf_adv350Common_55_10 : ReplayLeaf 115 7 := (decodeReplayLeaf 16 1573134713900471487446304350799287637202359683192169498750545173229259817400223080978096319445592869696933631697681387565508422412664691202001726977963630898749860955587143129311821440705544971277397426480362833893374234351354414877149268059980038 (-115347208190680572909/25000000000000000000:ℚ) true)
private def leaf_adv350Common_55_11 : ReplayLeaf 115 7 := (decodeReplayLeaf 16 1040654248240114233645053982998233885971272721519429779059507528605499033800907432699203905302235179763426733886743401475472845786818680286189210467383059742875213644022403263021594930106315051778308222097705153254068605594038308267652317953241350 (-288264801656734978269/62500000000000000000:ℚ) true)
private def leaf_adv350Common_55_12 : ReplayLeaf 115 7 := (decodeReplayLeaf 16 723032054358031780301263587958229715734307265924611351142440541725830331407067174045681546267368880352570505192658427564828065985016092515648310720757198167223309117104973985095964096440829349484422336252067759191071488967456691691639999090364678 (-2297969492040759748947/500000000000000000000:ℚ) true)
private def leaf_adv350Common_55_13 : ReplayLeaf 115 7 := (decodeReplayLeaf 16 2509738373001965358683170496796948884089355878211593299731590563580025406618071019556844030996475672802101090244995300146615328583012759418014852370898238575829767635113363392828852909559862458362370700959265402994190223773373630969597788204908806 (-572377178546058830379/125000000000000000000:ℚ) true)
private def leaf_adv350Common_55_14 : ReplayLeaf 115 7 := (decodeReplayLeaf 16 1249070566902942370503761262066810395419540132815302432310170718556113511461900564139836733812421559264361656682966585846230015485962675212645554761695501698257232238942536819563438576800861188292626953431964817238903858797583146681894849524945158 (-2300108533410381083343/500000000000000000000:ℚ) true)
private def leaf_adv350Common_55_15 : ReplayLeaf 115 7 := (decodeReplayLeaf 16 882972741595627291422157333258785803202865041194940241938060232434551666176541512124831852012027456079597915245434492140038269653213620807375771703714630875118017904122770158568723632355681844752526777789691443874160617582518266060237364596162822 (-1138290662961865832889/250000000000000000000:ℚ) true)
private def leaf_adv350Common_55_16 : ReplayLeaf 115 7 := (decodeReplayLeaf 16 225449814344062667564506850876713253427206621953046607254970936995284592696413406260261372226509144060195497786046999486752344440166412186965227257326028704778955252406109264143734323245499362145318641538230332088813705238269064257947164589334789 (-2309503104706462734399/500000000000000000000:ℚ) true)
private def leaf_adv350Common_55_17 : ReplayLeaf 115 7 := (decodeReplayLeaf 16 2094295599934662614251712596901677222682845828886397375825525968267042062452518374119575378845514301933865501573277449228635653329068812630032693922544585562788874553734167772660699393368315365126387362559375405995102206792763780362292130729349250 (-918431020279173/200000000000000:ℚ) true)
private def leaf_adv350Common_55_18 : ReplayLeaf 115 7 := (decodeReplayLeaf 16 836150543327366629929064607571619576145431352055498807379179686824303405448289080645719037824499401658801873391914718881043989705734602884011891659880849249302840824305856697396747868126494184861987824767873770029249836084218624149583244140519554 (-1152346358457960443613/250000000000000000000:ℚ) true)
private def leaf_adv350Common_55_19 : ReplayLeaf 115 7 := (decodeReplayLeaf 16 968671808231401331734835086832027724858159573971757220403725979232875417686914626008663430722828994259237013070428233934448697384125023384031021065154042889731243949140382514548308192661024226609152040958243901353303836390109992334896129968161026 (-1138611178953196597743/250000000000000000000:ℚ) true)
private def leaf_adv350Common_55_20 : ReplayLeaf 115 7 := (decodeReplayLeaf 16 1641897258299113665553812480613546885620608959219666614609125448558927765212834737361821371341927039496189685760577022820161552069623034417301644920040980012090341296682369948791424915256762610231503883711253943538776856740356488068647267194769669 (-2257897132131796451007/500000000000000000000:ℚ) true)
private def leaf_adv350Common_55_21 : ReplayLeaf 115 7 := (decodeReplayLeaf 16 890169118031518607705161479495559466607655716477798762280775901699783359622056066425106262715463758811271415649952567614692106191479242756756411089439092568496118721338927962093161988398594226730879224308816823175329961341362704778305789166829827 (-561761025466181868369/125000000000000000000:ℚ) true)
private def leaf_adv350Common_55_22 : ReplayLeaf 115 7 := (decodeReplayLeaf 16 1157498672602340633649928752360422188503358753545735709950216837598111650190683327793402385626721760996377903575270575805705582612075068782348715209279035533201477217026517927659493371478172699555788750719000072399954788704326355769194049983275138 (-2253630442385114324817/500000000000000000000:ℚ) true)
private def leaf_adv350Common_55_23 : ReplayLeaf 115 7 := (decodeReplayLeaf 16 799074455607632730169623523170817805997640558355964189291904362088304342438411422598155520429269059596309130762656526709874083331953675353911648678878438882282986150593283866350455772671832646366009029110551848616656177833262123606017091676389635 (-45048102611861067/10000000000000000:ℚ) true)
private def leaf_adv350Common_55_24 : ReplayLeaf 115 7 := (decodeReplayLeaf 16 1182316475335960753833387961959281315399203104068909006278062235338905734079910576938272091350268360241285367003667885392445883393402634436557601202855336952067174686244240807118816449686038162749058083498708201083977189898133010489496202677895427 (-2257397522132255064687/500000000000000000000:ℚ) true)
private def leaf_adv350Common_55_25 : ReplayLeaf 115 7 := (decodeReplayLeaf 16 3795940532916829637200479071288538607541710545120728614255267261243710116529858095607915147029154567164103468260131242650983472476796738263087459527010111652591106238751074295698304314447079461436239991129612949920423018499135668006238829127221377 (-546504956955050631/125000000000000000:ℚ) true)

private def tree_adv350Common_55 : ChartTree 115 7 :=
  .split 1 true
    (.split 0 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_adv350Common_55_0)
          (.leaf leaf_adv350Common_55_1))
        (.split 1 false
          (.split 2 true
            (.split 2 false
              (.leaf leaf_adv350Common_55_2)
              (.leaf leaf_adv350Common_55_3))
            (.leaf leaf_adv350Common_55_4))
          (.leaf leaf_adv350Common_55_5)))
      (.split 0 false
        (.split 2 true
          (.split 1 false
            (.leaf leaf_adv350Common_55_6)
            (.leaf leaf_adv350Common_55_7))
          (.leaf leaf_adv350Common_55_8))
        (.split 2 true
          (.split 1 false
            (.split 2 false
              (.leaf leaf_adv350Common_55_9)
              (.leaf leaf_adv350Common_55_10))
            (.split 2 false
              (.leaf leaf_adv350Common_55_11)
              (.leaf leaf_adv350Common_55_12)))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_adv350Common_55_13)
              (.leaf leaf_adv350Common_55_14))
            (.leaf leaf_adv350Common_55_15)))))
    (.split 0 true
      (.split 1 false
        (.leaf leaf_adv350Common_55_16)
        (.split 2 true
          (.split 0 false
            (.leaf leaf_adv350Common_55_17)
            (.split 2 false
              (.leaf leaf_adv350Common_55_18)
              (.leaf leaf_adv350Common_55_19)))
          (.leaf leaf_adv350Common_55_20)))
      (.split 2 true
        (.split 2 false
          (.split 1 false
            (.leaf leaf_adv350Common_55_21)
            (.leaf leaf_adv350Common_55_22))
          (.split 1 false
            (.leaf leaf_adv350Common_55_23)
            (.leaf leaf_adv350Common_55_24)))
        (.leaf leaf_adv350Common_55_25)))

private theorem support_adv350Common_55 : ∀ j, ((model_adv350Common_55.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_55_0_valid : leaf_adv350Common_55_0.Valid model_adv350Common_55 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_55) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) leaf_adv350Common_55_0 (by decide +kernel)
private theorem leaf_adv350Common_55_1_valid : leaf_adv350Common_55_1.Valid model_adv350Common_55 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_55) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_adv350Common_55_1 (by decide +kernel)
private theorem leaf_adv350Common_55_2_valid : leaf_adv350Common_55_2.Valid model_adv350Common_55 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_55) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false false) leaf_adv350Common_55_2 (by decide +kernel)
private theorem leaf_adv350Common_55_3_valid : leaf_adv350Common_55_3.Valid model_adv350Common_55 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_55) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_adv350Common_55_3 (by decide +kernel)
private theorem leaf_adv350Common_55_4_valid : leaf_adv350Common_55_4.Valid model_adv350Common_55 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_55) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 true true) leaf_adv350Common_55_4 (by decide +kernel)
private theorem leaf_adv350Common_55_5_valid : leaf_adv350Common_55_5.Valid model_adv350Common_55 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_55) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_adv350Common_55_5 (by decide +kernel)
private theorem leaf_adv350Common_55_6_valid : leaf_adv350Common_55_6.Valid model_adv350Common_55 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_55) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false).bisect 2 true false).bisect 1 false false) leaf_adv350Common_55_6 (by decide +kernel)
private theorem leaf_adv350Common_55_7_valid : leaf_adv350Common_55_7.Valid model_adv350Common_55 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_55) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false).bisect 2 true false).bisect 1 false true) leaf_adv350Common_55_7 (by decide +kernel)
private theorem leaf_adv350Common_55_8_valid : leaf_adv350Common_55_8.Valid model_adv350Common_55 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_55) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false).bisect 2 true true) leaf_adv350Common_55_8 (by decide +kernel)
private theorem leaf_adv350Common_55_9_valid : leaf_adv350Common_55_9.Valid model_adv350Common_55 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_55) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_adv350Common_55_9 (by decide +kernel)
private theorem leaf_adv350Common_55_10_valid : leaf_adv350Common_55_10.Valid model_adv350Common_55 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_55) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv350Common_55_10 (by decide +kernel)
private theorem leaf_adv350Common_55_11_valid : leaf_adv350Common_55_11.Valid model_adv350Common_55 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_55) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 2 false false) leaf_adv350Common_55_11 (by decide +kernel)
private theorem leaf_adv350Common_55_12_valid : leaf_adv350Common_55_12.Valid model_adv350Common_55 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_55) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_adv350Common_55_12 (by decide +kernel)
private theorem leaf_adv350Common_55_13_valid : leaf_adv350Common_55_13.Valid model_adv350Common_55 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_55) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true true).bisect 1 false false).bisect 2 false false) leaf_adv350Common_55_13 (by decide +kernel)
private theorem leaf_adv350Common_55_14_valid : leaf_adv350Common_55_14.Valid model_adv350Common_55 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_55) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true true).bisect 1 false false).bisect 2 false true) leaf_adv350Common_55_14 (by decide +kernel)
private theorem leaf_adv350Common_55_15_valid : leaf_adv350Common_55_15.Valid model_adv350Common_55 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_55) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true true).bisect 1 false true) leaf_adv350Common_55_15 (by decide +kernel)
private theorem leaf_adv350Common_55_16_valid : leaf_adv350Common_55_16.Valid model_adv350Common_55 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_55) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) leaf_adv350Common_55_16 (by decide +kernel)
private theorem leaf_adv350Common_55_17_valid : leaf_adv350Common_55_17.Valid model_adv350Common_55 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_55) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false) leaf_adv350Common_55_17 (by decide +kernel)
private theorem leaf_adv350Common_55_18_valid : leaf_adv350Common_55_18.Valid model_adv350Common_55 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_55) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false false) leaf_adv350Common_55_18 (by decide +kernel)
private theorem leaf_adv350Common_55_19_valid : leaf_adv350Common_55_19.Valid model_adv350Common_55 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_55) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false true) leaf_adv350Common_55_19 (by decide +kernel)
private theorem leaf_adv350Common_55_20_valid : leaf_adv350Common_55_20.Valid model_adv350Common_55 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_55) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true true) leaf_adv350Common_55_20 (by decide +kernel)
private theorem leaf_adv350Common_55_21_valid : leaf_adv350Common_55_21.Valid model_adv350Common_55 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_55) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 1 false false) leaf_adv350Common_55_21 (by decide +kernel)
private theorem leaf_adv350Common_55_22_valid : leaf_adv350Common_55_22.Valid model_adv350Common_55 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_55) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_adv350Common_55_22 (by decide +kernel)
private theorem leaf_adv350Common_55_23_valid : leaf_adv350Common_55_23.Valid model_adv350Common_55 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_55) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 1 false false) leaf_adv350Common_55_23 (by decide +kernel)
private theorem leaf_adv350Common_55_24_valid : leaf_adv350Common_55_24.Valid model_adv350Common_55 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_55) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 1 false true) leaf_adv350Common_55_24 (by decide +kernel)
private theorem leaf_adv350Common_55_25_valid : leaf_adv350Common_55_25.Valid model_adv350Common_55 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_55) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 2 true true) leaf_adv350Common_55_25 (by decide +kernel)

private theorem valid_adv350Common_55 : tree_adv350Common_55.Valid model_adv350Common_55 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_55_0_valid,leaf_adv350Common_55_1_valid⟩,⟨⟨⟨leaf_adv350Common_55_2_valid,leaf_adv350Common_55_3_valid⟩,leaf_adv350Common_55_4_valid⟩,leaf_adv350Common_55_5_valid⟩⟩,⟨⟨⟨leaf_adv350Common_55_6_valid,leaf_adv350Common_55_7_valid⟩,leaf_adv350Common_55_8_valid⟩,⟨⟨⟨leaf_adv350Common_55_9_valid,leaf_adv350Common_55_10_valid⟩,⟨leaf_adv350Common_55_11_valid,leaf_adv350Common_55_12_valid⟩⟩,⟨⟨leaf_adv350Common_55_13_valid,leaf_adv350Common_55_14_valid⟩,leaf_adv350Common_55_15_valid⟩⟩⟩⟩,⟨⟨leaf_adv350Common_55_16_valid,⟨⟨leaf_adv350Common_55_17_valid,⟨leaf_adv350Common_55_18_valid,leaf_adv350Common_55_19_valid⟩⟩,leaf_adv350Common_55_20_valid⟩⟩,⟨⟨⟨leaf_adv350Common_55_21_valid,leaf_adv350Common_55_22_valid⟩,⟨leaf_adv350Common_55_23_valid,leaf_adv350Common_55_24_valid⟩⟩,leaf_adv350Common_55_25_valid⟩⟩⟩

theorem middlePrimal_replay_adv350Common_55 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_55.orders model_adv350Common_55.signs := by
    simpa only [model_adv350Common_55,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_55.orders model_adv350Common_55.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_55.orders model_adv350Common_55.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_55.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_55_0_valid
    · exact cap_adv350Common_55_1_valid
    · exact cap_adv350Common_55_2_valid
    · exact cap_adv350Common_55_3_valid
    · exact cap_adv350Common_55_4_valid
    · exact cap_adv350Common_55_5_valid
    · exact cap_adv350Common_55_6_valid
  have hExtra : model_adv350Common_55.extra.eval (chartPoint p X)≤model_adv350Common_55.extra.bound := by
    simp only [model_adv350Common_55,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_55.signs i (model_adv350Common_55.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_55 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_55,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_55 valid_adv350Common_55
private def model_adv350Common_56 : ChartReplay 64 38 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 179051470106898876657451167875458027832835305299238427914039517183440242292037998930434331255353290794313460794221028433031975279170930869290368802233549186172461497777615548974546697150708716621297543486069240337225496502022551951047457834914739622535022783373135614780984370925959309362201876486443307856981028166611404970007331863200695220753695055478540224267025120412818286668673077823975933676296570580637833120265837378754990965011595907498310367293904012317831486923847856404949015102558040182457057774774991387147031408277988768312983279400192108976605013275443348084766776672817346992028486853968876300979956728984747481749011848558409000469064524057862715320248786703933773916134692139151173251930299291880076853686553077313416458547486401647499473007940784601891520490503401532113605727474429930537728761874274714651458197868615160322965212432385235077728208833119880869355971461070291463548613368469644831156453336584746101501381579375974313238242700350165716274925547743 j.val
  caps := ![cap_adv350Common_55_0,cap_adv350Common_55_1,cap_adv350Common_55_2,cap_adv350Common_55_4,cap_adv350Common_55_5,cap_adv350Common_55_6,cap_adv350Common_55_3]
  extra := asRow 0 0

private def leaf_adv350Common_56_0 : ReplayLeaf 38 7 := (decodeReplayLeaf 15 34391165667744650904502155092408164669008536206239452142763085119539008590977962621927039040206948549946131758957652849991526414391060370678284787769299540361682630417477152807194461643141488914381350295900471630954603049139761408 (-1131712064794773458577/250000000000000000000:ℚ) true)
private def leaf_adv350Common_56_1 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 3622856720387263022926804058881190909153208170398584184464394845511908994683847072066141011788165536343727344618788741360314112887419599216861443782361411015438419308888962876395189134070117281105008232462742809294198582492068511887308583082954882 (-2277667144862302029/500000000000000000:ℚ) true)
private def leaf_adv350Common_56_2 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 3600499310791650032312589183541107973237218354491010022632862021496791805534463343867607184226213537916836284379469176217676418910509690498608962354229775195345110756025766604870049093666367832236105002968549229890153868161514548955735764392239234 (-454709273065183491/100000000000000000:ℚ) true)
private def leaf_adv350Common_56_3 : ReplayLeaf 38 7 := (decodeReplayLeaf 15 32535926037649117546207421360867411513907729090502276076863551522905779558208078668687152342684755490840870911508190615273190698320841203683515327119002579492466156286107899815563756344550802183126942247093438930928865053333750018 (-1158891385171414273053/250000000000000000000:ℚ) true)
private def leaf_adv350Common_56_4 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 3291213619625756097962779184056181080635490537075042699500109470271250947378063154746064974779327953043983235260917001240945033033796091642037060367621707964954249917393178299729286100175055841337605856801727897053963261023110051876396553757249666 (-1127121239902424286087/250000000000000000000:ℚ) true)
private def leaf_adv350Common_56_5 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 3668593621165777855491473198120398866244122676336358727357586925164123051386639446318801937131307557254178117925296042433707395742180866076432196931099420975479344656563860823970738512855657338398933750301179270420716821808250049819770733174128770 (-1145081049979639332129/250000000000000000000:ℚ) true)
private def leaf_adv350Common_56_6 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 549103487749999527812945650708645888741331925847861994521466661098629691578224756538356136361792281544242789323637367606847538837658027516600419388582319729009922637557618575568860523237503352833896792412825502054140107110588620431728565848563842 (-1140325329781514193411/250000000000000000000:ℚ) true)
private def leaf_adv350Common_56_7 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 2066592526518390389449113124630436610655815953025788737109026890355037827674050275747271658465807353778540857233937313539157820522172462977613064539290188943453696508267325954988958239269337728279714671377613117233478088232095267101361416804556930 (-453118611197349428457/100000000000000000000:ℚ) true)
private def leaf_adv350Common_56_8 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 700692721332795454973031206129690726575246070803018274659876547855487877327896251983366490223067638374319348390455701669964640924669264753168517040530198919251511944940103076772534462402697054474420662390524631908627033539676454040616142623158402 (-1142613307185913690347/250000000000000000000:ℚ) true)
private def leaf_adv350Common_56_9 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 1206649935380598254299991590207228196360315646940154356224024178657685311813476699359431876804552634351465862868853206356644646682117073782277125005916658544145986937154807803235864925638493138469435650700539378572520656589426556027180535487357058 (-2262928438311744455367/500000000000000000000:ℚ) true)

private def tree_adv350Common_56 : ChartTree 38 7 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv350Common_56_0)
          (.leaf leaf_adv350Common_56_1))
        (.split 0 false
          (.leaf leaf_adv350Common_56_2)
          (.leaf leaf_adv350Common_56_3)))
      (.split 0 false
        (.leaf leaf_adv350Common_56_4)
        (.leaf leaf_adv350Common_56_5)))
    (.split 0 true
      (.split 1 false
        (.leaf leaf_adv350Common_56_6)
        (.split 0 false
          (.leaf leaf_adv350Common_56_7)
          (.leaf leaf_adv350Common_56_8)))
      (.leaf leaf_adv350Common_56_9))

private theorem support_adv350Common_56 : ∀ j, ((model_adv350Common_56.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_56_0_valid : leaf_adv350Common_56_0.Valid model_adv350Common_56 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_56) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_adv350Common_56_0 (by decide +kernel)
private theorem leaf_adv350Common_56_1_valid : leaf_adv350Common_56_1.Valid model_adv350Common_56 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_56) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv350Common_56_1 (by decide +kernel)
private theorem leaf_adv350Common_56_2_valid : leaf_adv350Common_56_2.Valid model_adv350Common_56 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_56) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv350Common_56_2 (by decide +kernel)
private theorem leaf_adv350Common_56_3_valid : leaf_adv350Common_56_3.Valid model_adv350Common_56 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_56) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv350Common_56_3 (by decide +kernel)
private theorem leaf_adv350Common_56_4_valid : leaf_adv350Common_56_4.Valid model_adv350Common_56 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_56) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) leaf_adv350Common_56_4 (by decide +kernel)
private theorem leaf_adv350Common_56_5_valid : leaf_adv350Common_56_5.Valid model_adv350Common_56 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_56) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true) leaf_adv350Common_56_5 (by decide +kernel)
private theorem leaf_adv350Common_56_6_valid : leaf_adv350Common_56_6.Valid model_adv350Common_56 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_56) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) leaf_adv350Common_56_6 (by decide +kernel)
private theorem leaf_adv350Common_56_7_valid : leaf_adv350Common_56_7.Valid model_adv350Common_56 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_56) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv350Common_56_7 (by decide +kernel)
private theorem leaf_adv350Common_56_8_valid : leaf_adv350Common_56_8.Valid model_adv350Common_56 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_56) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv350Common_56_8 (by decide +kernel)
private theorem leaf_adv350Common_56_9_valid : leaf_adv350Common_56_9.Valid model_adv350Common_56 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_56) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) leaf_adv350Common_56_9 (by decide +kernel)

private theorem valid_adv350Common_56 : tree_adv350Common_56.Valid model_adv350Common_56 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_56_0_valid,leaf_adv350Common_56_1_valid⟩,⟨leaf_adv350Common_56_2_valid,leaf_adv350Common_56_3_valid⟩⟩,⟨leaf_adv350Common_56_4_valid,leaf_adv350Common_56_5_valid⟩⟩,⟨⟨leaf_adv350Common_56_6_valid,⟨leaf_adv350Common_56_7_valid,leaf_adv350Common_56_8_valid⟩⟩,leaf_adv350Common_56_9_valid⟩⟩

theorem middlePrimal_replay_adv350Common_56 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_56.orders model_adv350Common_56.signs := by
    simpa only [model_adv350Common_56,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_56.orders model_adv350Common_56.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_56.orders model_adv350Common_56.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_56.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_55_0_valid
    · exact cap_adv350Common_55_1_valid
    · exact cap_adv350Common_55_2_valid
    · exact cap_adv350Common_55_4_valid
    · exact cap_adv350Common_55_5_valid
    · exact cap_adv350Common_55_6_valid
    · exact cap_adv350Common_55_3_valid
  have hExtra : model_adv350Common_56.extra.eval (chartPoint p X)≤model_adv350Common_56.extra.bound := by
    simp only [model_adv350Common_56,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_56.signs i (model_adv350Common_56.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_56 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_56,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_56 valid_adv350Common_56
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (7/2 : ℝ)≤p) (hb : p≤(15/4 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,false,false]],![![true,true,true],![true,true,false],![false,true,false]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350Common_55 p ha hb X h
  · exact middlePrimal_replay_adv350Common_56 p ha hb X h

#print axioms solution
