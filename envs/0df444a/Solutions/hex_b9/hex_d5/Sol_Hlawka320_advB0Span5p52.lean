-- Prove2me | solution 1 for Hlawka320.advB0Span5p52
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T16:01:12.218385+00:00
-- url     : https://prove2.me/submissions/290b63cc-c439-49b2-95a3-ba7c157e2b94

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower320B0Span5N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10226475851839, 10226475851842), (10454505610640, 10454505610643), (10684076151220, 10684076151223),
  (10915174654182, 10915174654185), (11147788594375, 11147788594378), (11381905729965, 11381905729968), (11617514092054, 11617514092057),
  (11854601974822, 11854601974825), (12093157926166, 12093157926169), (12333170738780, 12333170738783), (12574629441684, 12574629441687),
  (12817523292139, 12817523292142), (13061841767953, 13061841767956), (13307574560137, 13307574560140), (13554711565900, 13554711565903),
  (13803242881960, 13803242881963), (14053158798148, 14053158798151), (14304449791305, 14304449791308), (14557106519430, 14557106519433),
  (14811119816092, 14811119816095), (15066480685071, 15066480685074), (15323180295226, 15323180295229), (15581209975580, 15581209975583),
  (15840561210599, 15840561210602), (16101225635668, 16101225635671), (16363195032746, 16363195032749), (16626461326191, 16626461326194),
  (16891016578756, 16891016578759), (17156852987731, 17156852987734), (17423962881236, 17423962881239), (17692338714660, 17692338714663),
  (17961973067225, 17961973067228), (18232858638681, 18232858638684), (18504988246130, 18504988246133), (18778354820949, 18778354820952),
  (19052951405840, 19052951405843), (19328771151976, 19328771151979), (19605807316250, 19605807316253), (19884053258622, 19884053258625),
  (20163502439554, 20163502439557), (20444148417536, 20444148417539), (20725984846694, 20725984846697), (21009005474483, 21009005474486),
  (21293204139446, 21293204139449), (21578574769061, 21578574769064), (21865111377648, 21865111377651), (22152808064349, 22152808064352),
  (22441659011168, 22441659011171), (22731658481081, 22731658481084), (23022800816196, 23022800816199), (23315080435982, 23315080435985),
  (23608491835537, 23608491835540), (23903029583930, 23903029583933), (24198688322572, 24198688322575), (24495462763653, 24495462763656),
  (24793347688615, 24793347688618), (25092337946677, 25092337946680), (25392428453399, 25392428453402), (25693614189292, 25693614189295),
  (25995890198462, 25995890198465), (26299251587302, 26299251587305), (26603693523212, 26603693523215), (26909211233362, 26909211233365),
  (27215800003486, 27215800003489)
]

def supportGridAdverse375BLower320B0Span5N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower320B0Span5N64[i.val]!⟩

theorem supportGridValidAdverse375BLower320B0Span5N64 : supportGridAdverse375BLower320B0Span5N64.Valid (13/9:ℚ) (13/9:ℚ) := by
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
private def cap_adv320B0Span5p52_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p52_0_0_valid : cap_adv320B0Span5p52_0_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p52_0_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p52_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(10452569/25000000:ℚ),(3066149/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p52_0_1_valid : cap_adv320B0Span5p52_0_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p52_0_1) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p52_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(24185781/100000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p52_0_2_valid : cap_adv320B0Span5p52_0_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p52_0_2) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p52_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(4595667/20000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p52_0_3_valid : cap_adv320B0Span5p52_0_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p52_0_3) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p52_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(39062500081/39062500000:ℚ),(24185781/100000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p52_0_4_valid : cap_adv320B0Span5p52_0_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p52_0_4) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p52_0 : ChartReplay 64 76 5 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 154926622241266554196145379956314751973330945626484956585562810618851826284506937084493570135804220974946201594877343725852802748078153447029884981046628090467867836554718094560877684991015631008485175353465657181793814681562311481726415193265961365906201484364937183169001062190203718347865734702398706636474378363113758624007834884214511560818908578370505489113974639027314664694456886731032980684818096547701747124080792194698471593753064709416247155897057505999550647045008249933850659172043668737590984869252582057869163754348586601448037220488749770851200114134489536942837072833519881926618413764596749544542035109609029729524716182366044206349783515475548149616406680716905203660162204293356636431368214718455672263069077228164832981931610820896198696674149317030806817530949603127417635262625412811149118655875007693409817430527083674059020922390011352444000812343380911515138963199603456680709758345872429170285609095725633638509500624788947514560283423005219864258279613601153964924393506913412531187556422564033242140156048263613972731632948724781267688132487742062972644289392951632338504728239449726581106396221833656523108110596779548040860603885057166969394239013722034866851789763150604341527347805158711735281427808129387787754529750689861652684060143395941517136865898499310774693459319569553754014283703617042513030206630911247637242090008657583964837294668839959687182886223229620084945806014722581971838223646021285339870518878644118689866507029959283496720829161273385287737596568296277114036261719333108617039934261256883648046740126489421718569473930216857449871871396631294119426248351993299477960242375607025508056760079140438532365416066690477415435299170781946451824834337796190163845423144172271802299154540035664607629033220950111885782704931781316803193743964665159626408234208552756134713507940550165821926235881303757683943460630737980827663879345798663131922130852517339123226656042008511830943358132368683922638061875596849625807784 j.val
  caps := ![cap_adv320B0Span5p52_0_0,cap_adv320B0Span5p52_0_1,cap_adv320B0Span5p52_0_2,cap_adv320B0Span5p52_0_3,cap_adv320B0Span5p52_0_4]
  extra := asRow 0 0

private def leaf_adv320B0Span5p52_0_0 : ReplayLeaf 76 5 := (decodeReplayLeaf 16 514388971110622966615325414720194717520779818955522224691591553070224907864693101232858435322515958125869772015183336384368980858534955883358243131832188177866639792029678086783860924929906181225895845991078846636702729654563099040012564381237504 (-988523577934394103/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p52_0_1 : ReplayLeaf 76 5 := (decodeReplayLeaf 16 2735203007331402431320556328627804965506457060938906603007037345371643298330251803499409877159341941610258011938512015716232299564292239157954632930961113818768254378245469601920567437042219450135390237947782203346480305201043369677154376350613634 (-198429430977869586861/50000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p52_0_2 : ReplayLeaf 76 5 := (decodeReplayLeaf 16 1787681933224225004395154219203339715772836519829260550593364613105539638931047344900653409738651087616921836033650473816597094466142254648960797013234358663415586271053824961020125574975701605282889947958508929396730054132820838923064516720631938 (-987570807054024591717/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p52_0_3 : ReplayLeaf 76 5 := (decodeReplayLeaf 16 2092376878781601651467491598262109219882266845192415534041107105706744455096038980403612952337904197064222645811084059824970069200104329208990347876947148950093542322744270935603855474276459830033902718055888972428779831001183535906628962658889858 (-1576363303273167987/400000000000000000:ℚ) true)
private def leaf_adv320B0Span5p52_0_4 : ReplayLeaf 76 5 := (decodeReplayLeaf 16 2456759852267754263856208239352139533101265961090624506666260180053654189086595463784066442170684070286189751041493510991763870736857904251608945285751471351242107744471789967660421266180060619341816418825766684296007335869078034303074730578038914 (-39136695997301073/10000000000000000:ℚ) true)
private def leaf_adv320B0Span5p52_0_5 : ReplayLeaf 76 5 := (decodeReplayLeaf 16 2276621436749789564992028823810344413976024946047526794858419856041023553068299761372557554183635265439470649194129445082709519276820168290312259392016426245527678119028109879651377543988563888112011196443630702372736813288751398031801936788222082 (-15438177640117936419/3906250000000000000:ℚ) true)
private def leaf_adv320B0Span5p52_0_6 : ReplayLeaf 76 5 := (decodeReplayLeaf 16 3293047740345699492501091177670098708747671673060360772349328893115198104525401390884496313432576573444256520806674409107899756423386232451980126076779009017576744539390027133629962912635828920060318683727846579713146749100339950423741669833437314 (-948206075239141089/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p52_0_7 : ReplayLeaf 76 5 := (decodeReplayLeaf 16 2690940336821975636482134968354567385399315965418406824560601651993092616350536138282961006467834354847895945986476251901281486525338718764053434461590648330276272013153450591140180266474676969959344581879371971564480402609831357022780678822322306 (-19732046718047451/5000000000000000:ℚ) true)
private def leaf_adv320B0Span5p52_0_8 : ReplayLeaf 76 5 := (decodeReplayLeaf 16 711286555309964479944504973170839165506661183763847561368246636729847943429877415996930661285833354165477164809254734677520603030977465761686335659787102089238401255531519449104515749275635471747409767113805310893054301943337439243448111344582912 (-24452095866736399149/6250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p52_0_9 : ReplayLeaf 76 5 := (decodeReplayLeaf 16 3284655679524880633655347270679246546643136917389519315253427322392213773362503286178818299778789112824615768238688440047065746696434532731563110741440255533780621169644067886179689897155170403494933071665242030125171617039384676501357164143198338 (-18915793170345873/5000000000000000:ℚ) true)
private def leaf_adv320B0Span5p52_0_10 : ReplayLeaf 76 5 := (decodeReplayLeaf 16 3192630438383637611285228943155340428926669293291814587472473776834023540788776329435045578997428349251678769596940599518481798470804280849360037077613942635001950924072014989953029818170020917868475748377603707726287457315969694450827634031382658 (-919291731846917365647/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p52_0_11 : ReplayLeaf 76 5 := (decodeReplayLeaf 16 2799748709821463959880643871129792363104489936588523452597523378107600669252010058199112000482681244035984517404255033615840580993682570537144579231956958601375707968228747390492849794594881106058872755456483751104889457332100286539393191476363394 (-1935040837087757433771/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p52_0_12 : ReplayLeaf 76 5 := (decodeReplayLeaf 16 3337478257280929223611172102069189909896523873824732278756284499077296130157095592641405453775791497735871917197708363907212304131713367466639855817716027601408173414613554600326835831253296385458804486725161674770016544145383631533332215704498306 (-240249872701338951/62500000000000000:ℚ) true)
private def leaf_adv320B0Span5p52_0_13 : ReplayLeaf 76 5 := (decodeReplayLeaf 16 2855378808169999866790227163585878350508653149833938532618353858118254907362935888878307232742813218586853418011389297982218332625551654145887632505664522120701162180628887537685167787907183636144143302866890979578362512502675732694976243383861507 (-980363270979577509/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p52_0_14 : ReplayLeaf 76 5 := (decodeReplayLeaf 16 3206780928746669478921750643506713140393474644762582204380239083418906004251454384098591432945349245437017902673752035712897527388763159116309222949337636530231598496028507973315693446424966743910249017651947767198014771096010020996274956974596226 (-923366256390820329/250000000000000000:ℚ) true)

private def tree_adv320B0Span5p52_0 : ChartTree 76 5 :=
  .split 0 true
    (.split 2 true
      (.split 1 true
        (.split 0 false
          (.split 1 false
            (.leaf leaf_adv320B0Span5p52_0_0)
            (.leaf leaf_adv320B0Span5p52_0_1))
          (.split 2 false
            (.leaf leaf_adv320B0Span5p52_0_2)
            (.split 1 false
              (.leaf leaf_adv320B0Span5p52_0_3)
              (.leaf leaf_adv320B0Span5p52_0_4))))
        (.split 0 false
          (.leaf leaf_adv320B0Span5p52_0_5)
          (.split 2 false
            (.leaf leaf_adv320B0Span5p52_0_6)
            (.leaf leaf_adv320B0Span5p52_0_7))))
      (.split 0 false
        (.split 1 true
          (.split 1 false
            (.leaf leaf_adv320B0Span5p52_0_8)
            (.leaf leaf_adv320B0Span5p52_0_9))
          (.leaf leaf_adv320B0Span5p52_0_10))
        (.leaf leaf_adv320B0Span5p52_0_11)))
    (.split 2 true
      (.split 2 false
        (.leaf leaf_adv320B0Span5p52_0_12)
        (.leaf leaf_adv320B0Span5p52_0_13))
      (.leaf leaf_adv320B0Span5p52_0_14))

private theorem support_adv320B0Span5p52_0 : ∀ j, ((model_adv320B0Span5p52_0.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p52_0_0_valid : leaf_adv320B0Span5p52_0_0.Valid model_adv320B0Span5p52_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p52_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_adv320B0Span5p52_0_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p52_0_1_valid : leaf_adv320B0Span5p52_0_1.Valid model_adv320B0Span5p52_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p52_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv320B0Span5p52_0_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p52_0_2_valid : leaf_adv320B0Span5p52_0_2.Valid model_adv320B0Span5p52_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p52_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false) leaf_adv320B0Span5p52_0_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p52_0_3_valid : leaf_adv320B0Span5p52_0_3.Valid model_adv320B0Span5p52_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p52_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false) leaf_adv320B0Span5p52_0_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p52_0_4_valid : leaf_adv320B0Span5p52_0_4.Valid model_adv320B0Span5p52_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p52_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true) leaf_adv320B0Span5p52_0_4 (by decide +kernel)
private theorem leaf_adv320B0Span5p52_0_5_valid : leaf_adv320B0Span5p52_0_5.Valid model_adv320B0Span5p52_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p52_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true).bisect 0 false false) leaf_adv320B0Span5p52_0_5 (by decide +kernel)
private theorem leaf_adv320B0Span5p52_0_6_valid : leaf_adv320B0Span5p52_0_6.Valid model_adv320B0Span5p52_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p52_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true).bisect 0 false true).bisect 2 false false) leaf_adv320B0Span5p52_0_6 (by decide +kernel)
private theorem leaf_adv320B0Span5p52_0_7_valid : leaf_adv320B0Span5p52_0_7.Valid model_adv320B0Span5p52_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p52_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true).bisect 0 false true).bisect 2 false true) leaf_adv320B0Span5p52_0_7 (by decide +kernel)
private theorem leaf_adv320B0Span5p52_0_8_valid : leaf_adv320B0Span5p52_0_8.Valid model_adv320B0Span5p52_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true).bisect 0 false false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p52_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true).bisect 0 false false).bisect 1 true false).bisect 1 false false) leaf_adv320B0Span5p52_0_8 (by decide +kernel)
private theorem leaf_adv320B0Span5p52_0_9_valid : leaf_adv320B0Span5p52_0_9.Valid model_adv320B0Span5p52_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true).bisect 0 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p52_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true).bisect 0 false false).bisect 1 true false).bisect 1 false true) leaf_adv320B0Span5p52_0_9 (by decide +kernel)
private theorem leaf_adv320B0Span5p52_0_10_valid : leaf_adv320B0Span5p52_0_10.Valid model_adv320B0Span5p52_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p52_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true).bisect 0 false false).bisect 1 true true) leaf_adv320B0Span5p52_0_10 (by decide +kernel)
private theorem leaf_adv320B0Span5p52_0_11_valid : leaf_adv320B0Span5p52_0_11.Valid model_adv320B0Span5p52_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p52_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true).bisect 0 false true) leaf_adv320B0Span5p52_0_11 (by decide +kernel)
private theorem leaf_adv320B0Span5p52_0_12_valid : leaf_adv320B0Span5p52_0_12.Valid model_adv320B0Span5p52_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p52_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 2 false false) leaf_adv320B0Span5p52_0_12 (by decide +kernel)
private theorem leaf_adv320B0Span5p52_0_13_valid : leaf_adv320B0Span5p52_0_13.Valid model_adv320B0Span5p52_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p52_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 2 false true) leaf_adv320B0Span5p52_0_13 (by decide +kernel)
private theorem leaf_adv320B0Span5p52_0_14_valid : leaf_adv320B0Span5p52_0_14.Valid model_adv320B0Span5p52_0 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p52_0) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true true) leaf_adv320B0Span5p52_0_14 (by decide +kernel)

private theorem valid_adv320B0Span5p52_0 : tree_adv320B0Span5p52_0.Valid model_adv320B0Span5p52_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv320B0Span5p52_0_0_valid,leaf_adv320B0Span5p52_0_1_valid⟩,⟨leaf_adv320B0Span5p52_0_2_valid,⟨leaf_adv320B0Span5p52_0_3_valid,leaf_adv320B0Span5p52_0_4_valid⟩⟩⟩,⟨leaf_adv320B0Span5p52_0_5_valid,⟨leaf_adv320B0Span5p52_0_6_valid,leaf_adv320B0Span5p52_0_7_valid⟩⟩⟩,⟨⟨⟨leaf_adv320B0Span5p52_0_8_valid,leaf_adv320B0Span5p52_0_9_valid⟩,leaf_adv320B0Span5p52_0_10_valid⟩,leaf_adv320B0Span5p52_0_11_valid⟩⟩,⟨⟨leaf_adv320B0Span5p52_0_12_valid,leaf_adv320B0Span5p52_0_13_valid⟩,leaf_adv320B0Span5p52_0_14_valid⟩⟩

theorem middlePrimal_replay_adv320B0Span5p52_0 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p52_0.orders model_adv320B0Span5p52_0.signs := by
    simpa only [model_adv320B0Span5p52_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p52_0.orders model_adv320B0Span5p52_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p52_0.orders model_adv320B0Span5p52_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p52_0.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p52_0_0_valid
    · exact cap_adv320B0Span5p52_0_1_valid
    · exact cap_adv320B0Span5p52_0_2_valid
    · exact cap_adv320B0Span5p52_0_3_valid
    · exact cap_adv320B0Span5p52_0_4_valid
  have hExtra : model_adv320B0Span5p52_0.extra.eval (chartPoint p X)≤model_adv320B0Span5p52_0.extra.bound := by
    simp only [model_adv320B0Span5p52_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p52_0.signs i (model_adv320B0Span5p52_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p52_0 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p52_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p52_0 valid_adv320B0Span5p52_0
private def model_adv320B0Span5p52_1 : ChartReplay 64 12 3 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 8017096938706423618789620803594576287519521744362668456073373232346953744867559663581525043851762053002647053081510526401387643174237110063100528055824144173867795081823576582756834068800137413376087114126309461968205048034527308680970954414744434527165713462763906427121563027663988660810662505917686567277472 j.val
  caps := ![cap_adv320B0Span5p52_0_0,cap_adv320B0Span5p52_0_1,cap_adv320B0Span5p52_0_3]
  extra := asRow 0 0

private def leaf_adv320B0Span5p52_1_0 : ReplayLeaf 12 3 := (decodeReplayLeaf 16 3349033144885169700207517727596662802972676786084441968647201709459279837111489342144493867732044503709545703068262137593210162932814692291421121734944193588110434449769090333696797825490362174348336820923212838785295294788084585612835048769458306 (-198658742025143253657/50000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p52_1_1 : ReplayLeaf 12 3 := (decodeReplayLeaf 16 1151747510153982177002033543329677949665571103909650091827589314654936505771767919185964905885410267329042010124168533471302748711056518580548621051783967948029249609584442253164562043809840080745416106306734186886082839492864312795750341152555138 (-1964967506917941194811/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p52_1_2 : ReplayLeaf 12 3 := (decodeReplayLeaf 16 2927249506843099110671687272308591723946865490780946093183202708881663011063356509564353706627321412842428282262162124916427088645076242876290938321704621788733546068784751775716406380101600214345029621172501354489996600776927224804189842994159874 (-120906363460556583009/31250000000000000000:ℚ) true)

private def tree_adv320B0Span5p52_1 : ChartTree 12 3 :=
  .split 0 true
    (.split 0 false
      (.leaf leaf_adv320B0Span5p52_1_0)
      (.leaf leaf_adv320B0Span5p52_1_1))
    (.leaf leaf_adv320B0Span5p52_1_2)

private theorem support_adv320B0Span5p52_1 : ∀ j, ((model_adv320B0Span5p52_1.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p52_1_0_valid : leaf_adv320B0Span5p52_1_0.Valid model_adv320B0Span5p52_1 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p52_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false) leaf_adv320B0Span5p52_1_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p52_1_1_valid : leaf_adv320B0Span5p52_1_1.Valid model_adv320B0Span5p52_1 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p52_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false true) leaf_adv320B0Span5p52_1_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p52_1_2_valid : leaf_adv320B0Span5p52_1_2.Valid model_adv320B0Span5p52_1 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p52_1) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv320B0Span5p52_1_2 (by decide +kernel)

private theorem valid_adv320B0Span5p52_1 : tree_adv320B0Span5p52_1.Valid model_adv320B0Span5p52_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv320B0Span5p52_1_0_valid,leaf_adv320B0Span5p52_1_1_valid⟩,leaf_adv320B0Span5p52_1_2_valid⟩

theorem middlePrimal_replay_adv320B0Span5p52_1 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p52_1.orders model_adv320B0Span5p52_1.signs := by
    simpa only [model_adv320B0Span5p52_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p52_1.orders model_adv320B0Span5p52_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p52_1.orders model_adv320B0Span5p52_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p52_1.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p52_0_0_valid
    · exact cap_adv320B0Span5p52_0_1_valid
    · exact cap_adv320B0Span5p52_0_3_valid
  have hExtra : model_adv320B0Span5p52_1.extra.eval (chartPoint p X)≤model_adv320B0Span5p52_1.extra.bound := by
    simp only [model_adv320B0Span5p52_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p52_1.signs i (model_adv320B0Span5p52_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p52_1 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p52_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p52_1 valid_adv320B0Span5p52_1
private def model_adv320B0Span5p52_2 : ChartReplay 64 13 4 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 698761193605783388992799617334203919279186432708055552483786819570682149485852690010796495565260749370537751005211034415369307589610436985103195537522890646410453852075998086630876623709670647229214817974666345713288250558777162212679302119026257194306230245989396175391150558074697196939701419140548498359727308520042025164789476751881 j.val
  caps := ![cap_adv320B0Span5p52_0_0,cap_adv320B0Span5p52_0_4,cap_adv320B0Span5p52_0_1,cap_adv320B0Span5p52_0_3]
  extra := asRow 0 0

private def leaf_adv320B0Span5p52_2_0 : ReplayLeaf 13 4 := (decodeReplayLeaf 16 3365683932285079945056019304441605754800411257428785442230796392158335854855809769635489817502745289169317023408538944224871808550893635536061777328348272340751210403677512581513927370804186064075546875542209991291649840643174937353553090994626690 (-992876155381634560347/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p52_2_1 : ReplayLeaf 13 4 := (decodeReplayLeaf 16 1233629216667726821026316914637945917999772830984712101738183693281257272821606886256318610059916286093061492480604005362109370739321824070836368318706933913062169555066625804222740324943974381808761384845380015386494685052462423579297281410437250 (-1947752408395542060897/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p52_2_2 : ReplayLeaf 13 4 := (decodeReplayLeaf 16 3318965296615979729843531392763734958284237677312466683338764479944317950625624122936889810301045370766951562854923411500519105448899020972358405468523537893795621729487123984061509803073413428578246943015462182904071363571475842861972244081058051 (-955668831278005815381/250000000000000000000:ℚ) true)

private def tree_adv320B0Span5p52_2 : ChartTree 13 4 :=
  .split 0 true
    (.split 0 false
      (.leaf leaf_adv320B0Span5p52_2_0)
      (.leaf leaf_adv320B0Span5p52_2_1))
    (.leaf leaf_adv320B0Span5p52_2_2)

private theorem support_adv320B0Span5p52_2 : ∀ j, ((model_adv320B0Span5p52_2.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p52_2_0_valid : leaf_adv320B0Span5p52_2_0.Valid model_adv320B0Span5p52_2 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p52_2) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false) leaf_adv320B0Span5p52_2_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p52_2_1_valid : leaf_adv320B0Span5p52_2_1.Valid model_adv320B0Span5p52_2 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p52_2) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false true) leaf_adv320B0Span5p52_2_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p52_2_2_valid : leaf_adv320B0Span5p52_2_2.Valid model_adv320B0Span5p52_2 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p52_2) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv320B0Span5p52_2_2 (by decide +kernel)

private theorem valid_adv320B0Span5p52_2 : tree_adv320B0Span5p52_2.Valid model_adv320B0Span5p52_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv320B0Span5p52_2_0_valid,leaf_adv320B0Span5p52_2_1_valid⟩,leaf_adv320B0Span5p52_2_2_valid⟩

theorem middlePrimal_replay_adv320B0Span5p52_2 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p52_2.orders model_adv320B0Span5p52_2.signs := by
    simpa only [model_adv320B0Span5p52_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p52_2.orders model_adv320B0Span5p52_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p52_2.orders model_adv320B0Span5p52_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p52_2.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p52_0_0_valid
    · exact cap_adv320B0Span5p52_0_4_valid
    · exact cap_adv320B0Span5p52_0_1_valid
    · exact cap_adv320B0Span5p52_0_3_valid
  have hExtra : model_adv320B0Span5p52_2.extra.eval (chartPoint p X)≤model_adv320B0Span5p52_2.extra.bound := by
    simp only [model_adv320B0Span5p52_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p52_2.signs i (model_adv320B0Span5p52_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p52_2 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p52_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p52_2 valid_adv320B0Span5p52_2
private def cap_adv320B0Span5p52_3_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(3066149/50000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p52_3_2_valid : cap_adv320B0Span5p52_3_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p52_3_2) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p52_3_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p52_3_3_valid : cap_adv320B0Span5p52_3_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p52_3_3) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p52_3_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(10452569/25000000:ℚ),(4595667/20000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p52_3_6_valid : cap_adv320B0Span5p52_3_6.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p52_3_6) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p52_3 : ChartReplay 64 45 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 2893036920728156850190161017161810359048759819302746833286251898565013848338019208461278606458765395018544784781148153495635485392281440793941753012984640265459141246394120831320415582249851668209645348193851000222351523747047710729203864089868857054312955555627841829510770565850853683050164974165990793836322928480367040455626956584402434968174056580733370745604732577083104943261250817503276527474136894155267327065393975218164780368973728632311616075322585138975142493641436334487953751342685961401451179207018251341126617876376137618677824121544447289866453177038061950598490478541505766632876272642128057104683497408266123809975602011978922719579657824816332550816571042367353279738683948363455496324011136185237420490032073387800676913733399213698767355763862614037855132718323797910932287984234445608560813010484276314716735785649132850757776083454540755113538071095616906466196117010578712368568234208498970208999766232732401295506072477415672601365589309480519053293905095458921690516405650968976558530297113539618226671833163693072528277096091182872039740359441202925137955458636401403872938464379544703120548997813867030580894164548943520940251770649612 j.val
  caps := ![cap_adv320B0Span5p52_0_0,cap_adv320B0Span5p52_0_1,cap_adv320B0Span5p52_3_2,cap_adv320B0Span5p52_3_3,cap_adv320B0Span5p52_0_3,cap_adv320B0Span5p52_0_4,cap_adv320B0Span5p52_3_6]
  extra := asRow 0 0

private def leaf_adv320B0Span5p52_3_0 : ReplayLeaf 45 7 := (decodeReplayLeaf 16 542912913569285812157673687053671580956391048290146574376777678167715009657158941745649566404952655488303178101106586162000829083243463754303922183843657269994584704773739312212412138084452644782132589553841688908379688627946994631204104071176322 (-494010636654333912963/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p52_3_1 : ReplayLeaf 45 7 := (decodeReplayLeaf 16 990623198260687308750475354866204517276056787796721694440571249917150494143057083246131551091894536749167272474305476012311035168583547756951114256807879515318584814934212831369649329322513854007365626459989724349808661763432139585062596955992194 (-12410954709954464121/3125000000000000000:ℚ) true)
private def leaf_adv320B0Span5p52_3_2 : ReplayLeaf 45 7 := (decodeReplayLeaf 16 2639005985472863027195601346225122346204372873438191165534458415804435744489833353007323791994586895837048231452496928708971121401190263967298689265599583402495521715576222753045242819072936831634294167358865410088509318097401083758023999644201090 (-1926430060990461806649/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p52_3_3 : ReplayLeaf 45 7 := (decodeReplayLeaf 16 1166777136544898773517843015001180631448219932091933382155289042405149996355631473478689250633273521887655330457783258424226689695893802575821134433693076691676421991316254205605977861544261509860335301631207660508413738581251553773933616214495362 (-1987492457678733960969/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p52_3_4 : ReplayLeaf 45 7 := (decodeReplayLeaf 16 2784245393936498392332640437350530933267836371930784468618005978860134179418874500739360678008807140458071499440808619990657086597951407917018317091769029332878636600497039318730079540832499941119309140651602608780077460272589644835414529896394882 (-9557345658401883/2500000000000000:ℚ) true)
private def leaf_adv320B0Span5p52_3_5 : ReplayLeaf 45 7 := (decodeReplayLeaf 16 3431875696650532639255111853845504022205088975848560922569783064673318395631163446601886141020176020671571690700968079739437756024202697456795322573719793518911866686814374811410321078195971206117190510573031655606563584223219013176695374095302786 (-988180440523204341/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p52_3_6 : ReplayLeaf 45 7 := (decodeReplayLeaf 16 2633348357555084214109569041634915639514537356165115678183219615243034829395710987949662633420640669481131042732276975335982315504986008067519933123428270987603222571951106018582650433325852265662137642093703587290051946207890257934497384579047554 (-121941313061235114039/31250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p52_3_7 : ReplayLeaf 45 7 := (decodeReplayLeaf 16 3062411904541975652014832018174633281344630942447588043244821189991916613074091132423911283528005174270351615740569619603273565303517936429521064575925205089622284945920567773115090959210939839592614091480716332651728700988874141070618230505378053 (-1963903557548651925993/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p52_3_8 : ReplayLeaf 45 7 := (decodeReplayLeaf 16 3256066020658349923943045184211241118946885354409300120169945307463164695578610934559095220103541072528775233084809638734550705890555400067853161123130767421364098337257328875076467145413817826829549388252014370110575437398295952716569292314394752 (-9375574936304973/2500000000000000:ℚ) true)

private def tree_adv320B0Span5p52_3 : ChartTree 45 7 :=
  .split 1 false
    (.split 0 true
      (.split 2 true
        (.split 1 true
          (.split 0 false
            (.leaf leaf_adv320B0Span5p52_3_0)
            (.leaf leaf_adv320B0Span5p52_3_1))
          (.leaf leaf_adv320B0Span5p52_3_2))
        (.split 0 false
          (.leaf leaf_adv320B0Span5p52_3_3)
          (.leaf leaf_adv320B0Span5p52_3_4)))
      (.leaf leaf_adv320B0Span5p52_3_5))
    (.split 2 true
      (.split 2 false
        (.leaf leaf_adv320B0Span5p52_3_6)
        (.leaf leaf_adv320B0Span5p52_3_7))
      (.leaf leaf_adv320B0Span5p52_3_8))

private theorem support_adv320B0Span5p52_3 : ∀ j, ((model_adv320B0Span5p52_3.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p52_3_0_valid : leaf_adv320B0Span5p52_3_0.Valid model_adv320B0Span5p52_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p52_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false) leaf_adv320B0Span5p52_3_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p52_3_1_valid : leaf_adv320B0Span5p52_3_1.Valid model_adv320B0Span5p52_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p52_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true) leaf_adv320B0Span5p52_3_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p52_3_2_valid : leaf_adv320B0Span5p52_3_2.Valid model_adv320B0Span5p52_3 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p52_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_adv320B0Span5p52_3_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p52_3_3_valid : leaf_adv320B0Span5p52_3_3.Valid model_adv320B0Span5p52_3 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p52_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 0 false false) leaf_adv320B0Span5p52_3_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p52_3_4_valid : leaf_adv320B0Span5p52_3_4.Valid model_adv320B0Span5p52_3 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p52_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 0 false true) leaf_adv320B0Span5p52_3_4 (by decide +kernel)
private theorem leaf_adv320B0Span5p52_3_5_valid : leaf_adv320B0Span5p52_3_5.Valid model_adv320B0Span5p52_3 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p52_3) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) leaf_adv320B0Span5p52_3_5 (by decide +kernel)
private theorem leaf_adv320B0Span5p52_3_6_valid : leaf_adv320B0Span5p52_3_6.Valid model_adv320B0Span5p52_3 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p52_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false false) leaf_adv320B0Span5p52_3_6 (by decide +kernel)
private theorem leaf_adv320B0Span5p52_3_7_valid : leaf_adv320B0Span5p52_3_7.Valid model_adv320B0Span5p52_3 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p52_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false true) leaf_adv320B0Span5p52_3_7 (by decide +kernel)
private theorem leaf_adv320B0Span5p52_3_8_valid : leaf_adv320B0Span5p52_3_8.Valid model_adv320B0Span5p52_3 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p52_3) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true true) leaf_adv320B0Span5p52_3_8 (by decide +kernel)

private theorem valid_adv320B0Span5p52_3 : tree_adv320B0Span5p52_3.Valid model_adv320B0Span5p52_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv320B0Span5p52_3_0_valid,leaf_adv320B0Span5p52_3_1_valid⟩,leaf_adv320B0Span5p52_3_2_valid⟩,⟨leaf_adv320B0Span5p52_3_3_valid,leaf_adv320B0Span5p52_3_4_valid⟩⟩,leaf_adv320B0Span5p52_3_5_valid⟩,⟨⟨leaf_adv320B0Span5p52_3_6_valid,leaf_adv320B0Span5p52_3_7_valid⟩,leaf_adv320B0Span5p52_3_8_valid⟩⟩

theorem middlePrimal_replay_adv320B0Span5p52_3 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p52_3.orders model_adv320B0Span5p52_3.signs := by
    simpa only [model_adv320B0Span5p52_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p52_3.orders model_adv320B0Span5p52_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p52_3.orders model_adv320B0Span5p52_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p52_3.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p52_0_0_valid
    · exact cap_adv320B0Span5p52_0_1_valid
    · exact cap_adv320B0Span5p52_3_2_valid
    · exact cap_adv320B0Span5p52_3_3_valid
    · exact cap_adv320B0Span5p52_0_3_valid
    · exact cap_adv320B0Span5p52_0_4_valid
    · exact cap_adv320B0Span5p52_3_6_valid
  have hExtra : model_adv320B0Span5p52_3.extra.eval (chartPoint p X)≤model_adv320B0Span5p52_3.extra.bound := by
    simp only [model_adv320B0Span5p52_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p52_3.signs i (model_adv320B0Span5p52_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p52_3 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p52_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p52_3 valid_adv320B0Span5p52_3
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (16/5 : ℝ)≤p) (hb : p≤(13/4 : ℝ))
    (i : Fin 4) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 4 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]]]
    let S : Fin 4 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,true,false]],![![true,true,true],![true,false,false],![false,true,true]],![![true,true,true],![true,false,false],![false,true,false]],![![true,true,true],![true,false,false],![true,false,true]]]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span5p52_0 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p52_1 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p52_2 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p52_3 p ha hb X h

#print axioms solution
