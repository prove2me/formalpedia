-- Prove2me | solution 1 for Hlawka330.advB3Span2Cap64p38
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:54:29.941253+00:00
-- url     : https://prove2.me/submissions/c201f7a2-d354-4362-92b1-1de98eead397

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B3Span2N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10219431470762, 10219431470765), (10440217495370, 10440217495373), (10662345721351, 10662345721354),
  (10885804092135, 10885804092138), (11110580835706, 11110580835709), (11336664453846, 11336664453849), (11564043711935, 11564043711938),
  (11792707629269, 11792707629272), (12022645469865, 12022645469868), (12253846733720, 12253846733723), (12486301148492, 12486301148495),
  (12719998661592, 12719998661595), (12954929432642, 12954929432645), (13191083826289, 13191083826292), (13428452405353, 13428452405356),
  (13667025924289, 13667025924292), (13906795322944, 13906795322947), (14147751720584, 14147751720587), (14389886410197, 14389886410200),
  (14633190853036, 14633190853039), (14877656673397, 14877656673400), (15123275653618, 15123275653621), (15370039729293, 15370039729296),
  (15617940984678, 15617940984681), (15866971648290, 15866971648293), (16117124088681, 16117124088684), (16368390810385, 16368390810388),
  (16620764450022, 16620764450025), (16874237772560, 16874237772563), (17128803667715, 17128803667718), (17384455146494, 17384455146497),
  (17641185337869, 17641185337872), (17898987485575, 17898987485578), (18157854945027, 18157854945030), (18417781180351, 18417781180354),
  (18678759761523, 18678759761526), (18940784361609, 18940784361612), (19203848754111, 19203848754114), (19467946810396, 19467946810399),
  (19733072497223, 19733072497226), (19999219874355, 19999219874358), (20266383092248, 20266383092251), (20534556389827, 20534556389830),
  (20803734092326, 20803734092329), (21073910609211, 21073910609214), (21345080432165, 21345080432168), (21617238133141, 21617238133144),
  (21890378362481, 21890378362484), (22164495847087, 22164495847090), (22439585388662, 22439585388665), (22715641861999, 22715641862002),
  (22992660213324, 22992660213327), (23270635458695, 23270635458698), (23549562682443, 23549562682446), (23829437035671, 23829437035674),
  (24110253734788, 24110253734791), (24392008060092, 24392008060095), (24674695354398, 24674695354401), (24958311021700, 24958311021703),
  (25242850525876, 25242850525879), (25528309389434, 25528309389437), (25814683192285, 25814683192288), (26101967570560, 26101967570563),
  (26390158215456, 26390158215459)
]

def supportGridAdverse375BLower330B3Span2N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower330B3Span2N64[i.val]!⟩

theorem supportGridValidAdverse375BLower330B3Span2N64 : supportGridAdverse375BLower330B3Span2N64.Valid (7/5:ℚ) (7/5:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (69/20 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (222517462171/1000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (381153453621/2500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (1222517462171/1000000000000 : ℝ) ^ (69/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1222517462171/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(69/20:ℚ)) ⟨1222517462171, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6874894218097/5000000000000 : ℝ) ^ (69/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6874894218097/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(69/20:ℚ)) ⟨6874894218097, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (69/20 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(125451/100000:ℚ),(529257/250000:ℚ),(727283/1000000:ℚ),(222517462171/1000000000000:ℚ),(381153453621/2500000000000:ℚ)⟩
private def cap_Hlawka330_advB3Span2Cap64p38_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(5140773/100000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p38_0_0_valid : cap_Hlawka330_advB3Span2Cap64p38_0_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p38_0_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p38_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(246017/625000:ℚ),(4843193/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p38_0_1_valid : cap_Hlawka330_advB3Span2Cap64p38_0_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p38_0_1) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p38_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3364064110739/5000000000000:ℚ),(37710701/100000000:ℚ),(37710701/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p38_0_2_valid : cap_Hlawka330_advB3Span2Cap64p38_0_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p38_0_2) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p38_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5140773/100000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p38_0_3_valid : cap_Hlawka330_advB3Span2Cap64p38_0_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p38_0_3) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p38_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(4843193/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p38_0_4_valid : cap_Hlawka330_advB3Span2Cap64p38_0_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p38_0_4) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p38_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p38_0_5_valid : cap_Hlawka330_advB3Span2Cap64p38_0_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p38_0_5) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p38_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(21276947/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p38_0_6_valid : cap_Hlawka330_advB3Span2Cap64p38_0_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p38_0_6) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p38_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p38_0_7_valid : cap_Hlawka330_advB3Span2Cap64p38_0_7.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p38_0_7) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p38_0 : ChartReplay 64 52 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 38610353025997580537541310567211856733504182040783682737137271483408368465838784842997983059428016652490066499611319298424585036580087588647666030272913160844160862939134304185264277262321216825283369030212043398222919617822129474298483011114468582958113617974137627340932286835949958861786577491937279518158472850240433485026525819857212502197189693695344843241090047207137125061651598499379337589713651539864974216999008783774012796395909962336242291722260620455249294208671697170144895159263672059201670130500094784752864314121680442923325197334479460456895486556623975603615416594754661205401221204903893923861002845515076927738013186107576271255757322331489077940820774997939583831374364657560964057929599477790470488381003090654565347554823004669098351682617990279858317888424999585470851135394582211737480176807758012892335473434387560159415168376947147222760947564181457259078616755091548926409765305590199237340381178770495298995362355027195560614974043339474918701344966983287851803701000341387166832043881503120496088812971096646872992864602784917708519522102063785495855224017831293633671539200234778087884835631438486960241678783041092765278780275606759738668765462097934958884090807130436531421883818903891124223538331725231054628993344146044653510576789332023594403350853505365216115400188157169099865376706410040159310028402194985 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p38_0_0,cap_Hlawka330_advB3Span2Cap64p38_0_1,cap_Hlawka330_advB3Span2Cap64p38_0_2,cap_Hlawka330_advB3Span2Cap64p38_0_3,cap_Hlawka330_advB3Span2Cap64p38_0_4,cap_Hlawka330_advB3Span2Cap64p38_0_5,cap_Hlawka330_advB3Span2Cap64p38_0_6,cap_Hlawka330_advB3Span2Cap64p38_0_7]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p38_0_0 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 2197034829547524397041283018643667596891541473138213727200806763257049456073015163827753185580598989581765518971044612222865308840165813798621306055201077087717300887057326784576128326336737185585535303834372973196861156259476283810973058502905989 (-112797053601562483971/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p38_0_1 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 2658025064061426819781963903383498781306456219112848008887788723391492918329929088061888331383763272584910356375825543302797652385798978305281264323076132054717322181708127283037361593674346586889702953755228649299613942461613858769634938481221767 (-69614832635690495973/15625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p38_0_2 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 2057063829706079543854208309096412750453488406414679056016544493196810963322098648647166565219207592407000984131796023294335216735519618208463893987706416646330827355136858178642522875425550082531617448132477991505365783804057973425810790325575936 (-2250336811520496646881/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p38_0_3 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 1955870225001214744003098679945631398419929694820824208079784775144585005497118099333106227084893065780130032436718379985149268057207617207689345992622828701196879187459622889948429360894683968336737371498222529586919434446811036553041277832265985 (-1121262741651504790323/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p38_0_4 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 1482201047559435755690090744760766694043193016876461164468722597100483499863924575944750129166155513961636268137113627056524551409873004264187410016244330205409701452592574904091475973968005812907425113503468422795562785040734047259521425348808962 (-560622192512638074699/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p38_0_5 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 1242110878932487218892810122627621277867960882182973724304255590279179272546805484119380370654046920889358159727258734819634662628446667173771793182290948631958186829226873327683131214319093341243725916950994501118119777517688523145901908622516738 (-5633069383670349/1250000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p38_0_6 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 2364373183906703765136843806247115485837377885101837676673349353491928809784695068426764501170526625257613423023648489720380579782016555675943238368948089029670646818018607962009441831205900584703327267520481408221155667887339796452882102171218181 (-223003955519488622757/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p38_0_7 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 2024700595609165751378211155983155932786975973520653576363744284024556008216098760234291870685736685772773110079469336640342653715454502886635470659950710443918195771756483241167540165284043771763200094625458110391900769939675169232316300988850309 (-2215113677181419975697/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p38_0_8 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 3043813041097340872175253507816597788595310765202198848233047495907554025459210076234492208555756034197166408853099333342479298393881791167795492910097712726863832217720424467921504955331854517716617971861846611145343906646433219037235844706922625 (-2233020666978782802003/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p38_0_9 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 1212071473912363305831600196563695889947987732470016944934454365349842852643790207364495442667904158929623328780120355206206121275693184982866998938379265321802815790319471718002735296509692077755802433939323414466962411101583141884068994310860930 (-2253382626741603797703/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p38_0_10 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 1588647380633802291567022421386594966510529532412924657684398358460416065340136121124117673010963722324656509613511248496500133405918749394624734907632937042615411445009553537720130231131796820071346698267178935939309089165932901385741049193578758 (-449169627132779575767/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p38_0_11 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 2409782388241547476126262148642447680222902272048215833879400034587713732948290183660718209226742972697351040317959820954712529874018093661861372834633120698540192457270649884260405200147280970730249995313450443973051883423616066207858853727420546 (-55428051681129139617/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p38_0_12 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 2188421447950782868295752676299026443872885315248874807737197964051342210826029642944299672185574499444688913131878290217480927795978463939088562870852309330162056975034743917104721916903157707287614437486336805179347039728715657755098893508857986 (-536098738314730522533/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p38_0_13 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 1198118158819865663933388086978435093607439428712315101627504204681525819631795023493144138256309630939723491697849082125745889431943443050997184536965149466053220493479038225257720647215843985741689303182112098228152517289053684281192208258191489 (-222635398859069076879/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p38_0_14 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 802767571866987258480133094939097702432238815684082740339330044160885557980303041348077232412887249394044873581178561182531789055478199010556055351534913000749199127150990258275652082704053346039807367366481247530509606142697080605645918433935490 (-1131008811866682863259/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p38_0_15 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 868672663705689319770955580474676310081507217415554773571559203694129368551083663954044986997249974662601819657875038993273989638929997564160126257063653805451372197924395319484586185924538471867987992111245309958559856348556466009235693853507713 (-224450339787523848993/50000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p38_0 : ChartTree 52 8 :=
  .split 2 false
    (.split 1 false
      (.leaf leaf_Hlawka330_advB3Span2Cap64p38_0_0)
      (.split 1 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p38_0_1)
        (.split 2 true
          (.split 0 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p38_0_2)
            (.split 0 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p38_0_3)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p38_0_4)))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p38_0_5))))
    (.split 2 true
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p38_0_6)
        (.split 1 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p38_0_7)
          (.split 0 true
            (.split 0 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p38_0_8)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p38_0_9))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p38_0_10))))
      (.split 1 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p38_0_11)
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p38_0_12)
          (.split 0 true
            (.split 0 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p38_0_13)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p38_0_14))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p38_0_15)))))

private theorem support_Hlawka330_advB3Span2Cap64p38_0 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p38_0.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p38_0_0_valid : leaf_Hlawka330_advB3Span2Cap64p38_0_0.Valid model_Hlawka330_advB3Span2Cap64p38_0 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p38_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p38_0_1_valid : leaf_Hlawka330_advB3Span2Cap64p38_0_1.Valid model_Hlawka330_advB3Span2Cap64p38_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p38_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p38_0_2_valid : leaf_Hlawka330_advB3Span2Cap64p38_0_2.Valid model_Hlawka330_advB3Span2Cap64p38_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p38_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p38_0_3_valid : leaf_Hlawka330_advB3Span2Cap64p38_0_3.Valid model_Hlawka330_advB3Span2Cap64p38_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p38_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p38_0_4_valid : leaf_Hlawka330_advB3Span2Cap64p38_0_4.Valid model_Hlawka330_advB3Span2Cap64p38_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p38_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p38_0_5_valid : leaf_Hlawka330_advB3Span2Cap64p38_0_5.Valid model_Hlawka330_advB3Span2Cap64p38_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p38_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p38_0_6_valid : leaf_Hlawka330_advB3Span2Cap64p38_0_6.Valid model_Hlawka330_advB3Span2Cap64p38_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p38_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p38_0_7_valid : leaf_Hlawka330_advB3Span2Cap64p38_0_7.Valid model_Hlawka330_advB3Span2Cap64p38_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p38_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p38_0_8_valid : leaf_Hlawka330_advB3Span2Cap64p38_0_8.Valid model_Hlawka330_advB3Span2Cap64p38_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p38_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p38_0_9_valid : leaf_Hlawka330_advB3Span2Cap64p38_0_9.Valid model_Hlawka330_advB3Span2Cap64p38_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p38_0_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p38_0_10_valid : leaf_Hlawka330_advB3Span2Cap64p38_0_10.Valid model_Hlawka330_advB3Span2Cap64p38_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p38_0_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p38_0_11_valid : leaf_Hlawka330_advB3Span2Cap64p38_0_11.Valid model_Hlawka330_advB3Span2Cap64p38_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p38_0_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p38_0_12_valid : leaf_Hlawka330_advB3Span2Cap64p38_0_12.Valid model_Hlawka330_advB3Span2Cap64p38_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p38_0_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p38_0_13_valid : leaf_Hlawka330_advB3Span2Cap64p38_0_13.Valid model_Hlawka330_advB3Span2Cap64p38_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 1 false true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 1 false true).bisect 0 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p38_0_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p38_0_14_valid : leaf_Hlawka330_advB3Span2Cap64p38_0_14.Valid model_Hlawka330_advB3Span2Cap64p38_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 1 false true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 1 false true).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p38_0_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p38_0_15_valid : leaf_Hlawka330_advB3Span2Cap64p38_0_15.Valid model_Hlawka330_advB3Span2Cap64p38_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 1 false true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p38_0_15 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p38_0 : tree_Hlawka330_advB3Span2Cap64p38_0.Valid model_Hlawka330_advB3Span2Cap64p38_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_Hlawka330_advB3Span2Cap64p38_0_0_valid,⟨leaf_Hlawka330_advB3Span2Cap64p38_0_1_valid,⟨⟨leaf_Hlawka330_advB3Span2Cap64p38_0_2_valid,⟨leaf_Hlawka330_advB3Span2Cap64p38_0_3_valid,leaf_Hlawka330_advB3Span2Cap64p38_0_4_valid⟩⟩,leaf_Hlawka330_advB3Span2Cap64p38_0_5_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p38_0_6_valid,⟨leaf_Hlawka330_advB3Span2Cap64p38_0_7_valid,⟨⟨leaf_Hlawka330_advB3Span2Cap64p38_0_8_valid,leaf_Hlawka330_advB3Span2Cap64p38_0_9_valid⟩,leaf_Hlawka330_advB3Span2Cap64p38_0_10_valid⟩⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p38_0_11_valid,⟨leaf_Hlawka330_advB3Span2Cap64p38_0_12_valid,⟨⟨leaf_Hlawka330_advB3Span2Cap64p38_0_13_valid,leaf_Hlawka330_advB3Span2Cap64p38_0_14_valid⟩,leaf_Hlawka330_advB3Span2Cap64p38_0_15_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_0 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p38_0.orders model_Hlawka330_advB3Span2Cap64p38_0.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p38_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p38_0.orders model_Hlawka330_advB3Span2Cap64p38_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p38_0.orders model_Hlawka330_advB3Span2Cap64p38_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p38_0.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p38_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p38_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p38_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p38_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p38_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p38_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p38_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p38_0_7_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p38_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p38_0.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p38_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p38_0.signs i (model_Hlawka330_advB3Span2Cap64p38_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p38_0 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p38_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p38_0 valid_Hlawka330_advB3Span2Cap64p38_0

private def model_Hlawka330_advB3Span2Cap64p38_1 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p38_1_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 3681750942035350047567830216520633702036627342042593643307835994587349049403066657482928579272249065527407397410987974301473154408643929606158163688567058115509532300220189924130480833818253523350598716832382528692003376183400471600380231042052139 (-281618167891629067887/62500000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p38_1 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p38_1_0

private theorem support_Hlawka330_advB3Span2Cap64p38_1 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p38_1.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p38_1_0_valid : leaf_Hlawka330_advB3Span2Cap64p38_1_0.Valid model_Hlawka330_advB3Span2Cap64p38_1 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_1) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p38_1_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p38_1 : tree_Hlawka330_advB3Span2Cap64p38_1.Valid model_Hlawka330_advB3Span2Cap64p38_1 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p38_1_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_1 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p38_1.orders model_Hlawka330_advB3Span2Cap64p38_1.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p38_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p38_1.orders model_Hlawka330_advB3Span2Cap64p38_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p38_1.orders model_Hlawka330_advB3Span2Cap64p38_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p38_1.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p38_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p38_1.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p38_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p38_1.signs i (model_Hlawka330_advB3Span2Cap64p38_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p38_1 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p38_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p38_1 valid_Hlawka330_advB3Span2Cap64p38_1

private def model_Hlawka330_advB3Span2Cap64p38_2 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p38_2_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 3839169036062806970716345985729672600124815781940261377488074542981344531284613405277118461072854371932647788064959565529759052858339853650299663622341880417642003796824968693168481826599680376653607609720448681651055068640541208025596406862794795 (-281618167891629067887/62500000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p38_2 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p38_2_0

private theorem support_Hlawka330_advB3Span2Cap64p38_2 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p38_2.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p38_2_0_valid : leaf_Hlawka330_advB3Span2Cap64p38_2_0.Valid model_Hlawka330_advB3Span2Cap64p38_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_2) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p38_2_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p38_2 : tree_Hlawka330_advB3Span2Cap64p38_2.Valid model_Hlawka330_advB3Span2Cap64p38_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p38_2_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_2 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p38_2.orders model_Hlawka330_advB3Span2Cap64p38_2.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p38_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p38_2.orders model_Hlawka330_advB3Span2Cap64p38_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p38_2.orders model_Hlawka330_advB3Span2Cap64p38_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p38_2.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p38_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p38_2.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p38_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p38_2.signs i (model_Hlawka330_advB3Span2Cap64p38_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p38_2 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p38_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p38_2 valid_Hlawka330_advB3Span2Cap64p38_2

private def model_Hlawka330_advB3Span2Cap64p38_3 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p38_3_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 3839169036062806970716345985729594731624662733953468416933026011622987832146967855254563649456651464434998547507462482503364331127400819586495784097798121449911317053094646669675023926152067160155382844959155286477558636870609907315359443113074731 (-281618167690499023497/62500000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p38_3 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p38_3_0

private theorem support_Hlawka330_advB3Span2Cap64p38_3 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p38_3.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p38_3_0_valid : leaf_Hlawka330_advB3Span2Cap64p38_3_0.Valid model_Hlawka330_advB3Span2Cap64p38_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_3) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p38_3_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p38_3 : tree_Hlawka330_advB3Span2Cap64p38_3.Valid model_Hlawka330_advB3Span2Cap64p38_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p38_3_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_3 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p38_3.orders model_Hlawka330_advB3Span2Cap64p38_3.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p38_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p38_3.orders model_Hlawka330_advB3Span2Cap64p38_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p38_3.orders model_Hlawka330_advB3Span2Cap64p38_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p38_3.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p38_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p38_3.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p38_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p38_3.signs i (model_Hlawka330_advB3Span2Cap64p38_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p38_3 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p38_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p38_3 valid_Hlawka330_advB3Span2Cap64p38_3

private def model_Hlawka330_advB3Span2Cap64p38_4 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p38_4_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 3566771998898447292469667343433319081508483886665449931410784846014340472752404830291760279566532648984824253029406936608258910157649255418437531813549441786734282479979834537664160936127144331360794313126197303636296530563540203460059172393922594 (-1126819695175177870347/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p38_4 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p38_4_0

private theorem support_Hlawka330_advB3Span2Cap64p38_4 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p38_4.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p38_4_0_valid : leaf_Hlawka330_advB3Span2Cap64p38_4_0.Valid model_Hlawka330_advB3Span2Cap64p38_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_4) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p38_4_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p38_4 : tree_Hlawka330_advB3Span2Cap64p38_4.Valid model_Hlawka330_advB3Span2Cap64p38_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p38_4_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_4 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p38_4.orders model_Hlawka330_advB3Span2Cap64p38_4.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p38_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p38_4.orders model_Hlawka330_advB3Span2Cap64p38_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p38_4.orders model_Hlawka330_advB3Span2Cap64p38_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p38_4.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p38_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p38_4.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p38_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p38_4.signs i (model_Hlawka330_advB3Span2Cap64p38_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p38_4 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p38_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p38_4 valid_Hlawka330_advB3Span2Cap64p38_4

private def model_Hlawka330_advB3Span2Cap64p38_5 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 799813920048176326639030665675188894272939290237105 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p38_5_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 2822550271690941309045650363917951972860324394933943047002498991839861037342040018160744211467686316402571883122953480621218855400445671476998520846643971537904492624897298003741672900298725189281820323429295643340135588526186875552574687933493248 (-282022966923968902389/62500000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p38_5 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p38_5_0

private theorem support_Hlawka330_advB3Span2Cap64p38_5 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p38_5.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p38_5_0_valid : leaf_Hlawka330_advB3Span2Cap64p38_5_0.Valid model_Hlawka330_advB3Span2Cap64p38_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_5) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p38_5_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p38_5 : tree_Hlawka330_advB3Span2Cap64p38_5.Valid model_Hlawka330_advB3Span2Cap64p38_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p38_5_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_5 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![false,true,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p38_5.orders model_Hlawka330_advB3Span2Cap64p38_5.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p38_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p38_5.orders model_Hlawka330_advB3Span2Cap64p38_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p38_5.orders model_Hlawka330_advB3Span2Cap64p38_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p38_5.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p38_5.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p38_5.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p38_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p38_5.signs i (model_Hlawka330_advB3Span2Cap64p38_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p38_5 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p38_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p38_5 valid_Hlawka330_advB3Span2Cap64p38_5

private def model_Hlawka330_advB3Span2Cap64p38_6 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 3563556440944858167137502133464008256275915971224528 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p38_6_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 804203040544804418658096980791930463330709971844597912018783889731035232923896031316215908442963662892541251505310651421501014930793269221542832261474645967016318900056068088436449040793621136760344510749330865981669398078378741803 (-521435025962710983/125000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p38_6 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p38_6_0

private theorem support_Hlawka330_advB3Span2Cap64p38_6 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p38_6.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p38_6_0_valid : leaf_Hlawka330_advB3Span2Cap64p38_6_0.Valid model_Hlawka330_advB3Span2Cap64p38_6 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_6) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p38_6_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p38_6 : tree_Hlawka330_advB3Span2Cap64p38_6.Valid model_Hlawka330_advB3Span2Cap64p38_6 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p38_6_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_6 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![false,true,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p38_6.orders model_Hlawka330_advB3Span2Cap64p38_6.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p38_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p38_6.orders model_Hlawka330_advB3Span2Cap64p38_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p38_6.orders model_Hlawka330_advB3Span2Cap64p38_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p38_6.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p38_6.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p38_6.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p38_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p38_6.signs i (model_Hlawka330_advB3Span2Cap64p38_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p38_6 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p38_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p38_6 valid_Hlawka330_advB3Span2Cap64p38_6

private def model_Hlawka330_advB3Span2Cap64p38_7 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 905564522556740835801359816764899188795961087050125 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p38_7_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 3502654143303208396741072216980143175118812999199823001842472279384687634765461085038699483061137110548247956681149444407042428074712905530856032925626712616722595429178101259043213644487045357164650287512788216887392347684121931341282790554472482 (-100856053114521459/25000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p38_7 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p38_7_0

private theorem support_Hlawka330_advB3Span2Cap64p38_7 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p38_7.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p38_7_0_valid : leaf_Hlawka330_advB3Span2Cap64p38_7_0.Valid model_Hlawka330_advB3Span2Cap64p38_7 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_7) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p38_7_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p38_7 : tree_Hlawka330_advB3Span2Cap64p38_7.Valid model_Hlawka330_advB3Span2Cap64p38_7 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p38_7_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_7 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![false,true,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p38_7.orders model_Hlawka330_advB3Span2Cap64p38_7.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p38_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p38_7.orders model_Hlawka330_advB3Span2Cap64p38_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p38_7.orders model_Hlawka330_advB3Span2Cap64p38_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p38_7.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p38_7.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p38_7.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p38_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p38_7.signs i (model_Hlawka330_advB3Span2Cap64p38_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p38_7 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p38_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p38_7 valid_Hlawka330_advB3Span2Cap64p38_7

private def model_Hlawka330_advB3Span2Cap64p38_8 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 905564522556740835801359816764899188795961087050125 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p38_8_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 3515003149751313623912613276151607034055011469365686414740035697273741926656559741805446825584334349617771362661278235348501256013488124554877640099238806154504546877879645020029733660289941806912299911907800386047840244344179743494815813319385122 (-1012116338053422161403/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p38_8 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p38_8_0

private theorem support_Hlawka330_advB3Span2Cap64p38_8 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p38_8.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p38_8_0_valid : leaf_Hlawka330_advB3Span2Cap64p38_8_0.Valid model_Hlawka330_advB3Span2Cap64p38_8 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_8) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p38_8_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p38_8 : tree_Hlawka330_advB3Span2Cap64p38_8.Valid model_Hlawka330_advB3Span2Cap64p38_8 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p38_8_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_8 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![false,true,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p38_8.orders model_Hlawka330_advB3Span2Cap64p38_8.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p38_8,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p38_8.orders model_Hlawka330_advB3Span2Cap64p38_8.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p38_8.orders model_Hlawka330_advB3Span2Cap64p38_8.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p38_8.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p38_8.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p38_8.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p38_8,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p38_8.signs i (model_Hlawka330_advB3Span2Cap64p38_8.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p38_8 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p38_8,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p38_8 valid_Hlawka330_advB3Span2Cap64p38_8

private def model_Hlawka330_advB3Span2Cap64p38_9 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 3517520727275816221064706842091839194331713589649812 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p38_9_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 3551476563572813569657064685189852961660165241854047856084423081840986664887523308178683914802816558568385586228162252147531819009089580820598403953005429347016368331694122366694817276693324302725359420277041777418902114862562280207948725553889331 (-68850675957830228553/15625000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p38_9 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p38_9_0

private theorem support_Hlawka330_advB3Span2Cap64p38_9 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p38_9.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p38_9_0_valid : leaf_Hlawka330_advB3Span2Cap64p38_9_0.Valid model_Hlawka330_advB3Span2Cap64p38_9 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_9) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p38_9_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p38_9 : tree_Hlawka330_advB3Span2Cap64p38_9.Valid model_Hlawka330_advB3Span2Cap64p38_9 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p38_9_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_9 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![false,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p38_9.orders model_Hlawka330_advB3Span2Cap64p38_9.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p38_9,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p38_9.orders model_Hlawka330_advB3Span2Cap64p38_9.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p38_9.orders model_Hlawka330_advB3Span2Cap64p38_9.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p38_9.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p38_9.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p38_9.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p38_9,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p38_9.signs i (model_Hlawka330_advB3Span2Cap64p38_9.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p38_9 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p38_9,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p38_9 valid_Hlawka330_advB3Span2Cap64p38_9

private def model_Hlawka330_advB3Span2Cap64p38_10 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 3517520727275816221064706842091839194331713589649812 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p38_10_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 3494787032337391097215387838024291466337980933927982377334982600305646889406985231228990150793123153647688453169560222038555371853790240663147024877352120902321539351649160073226287003798177751556601349600406770044486709864736658721021529877123106 (-218416038407346985629/50000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p38_10 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p38_10_0

private theorem support_Hlawka330_advB3Span2Cap64p38_10 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p38_10.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p38_10_0_valid : leaf_Hlawka330_advB3Span2Cap64p38_10_0.Valid model_Hlawka330_advB3Span2Cap64p38_10 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_10) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p38_10_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p38_10 : tree_Hlawka330_advB3Span2Cap64p38_10.Valid model_Hlawka330_advB3Span2Cap64p38_10 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p38_10_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_10 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![false,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p38_10.orders model_Hlawka330_advB3Span2Cap64p38_10.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p38_10,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p38_10.orders model_Hlawka330_advB3Span2Cap64p38_10.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p38_10.orders model_Hlawka330_advB3Span2Cap64p38_10.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p38_10.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p38_10.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p38_10.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p38_10,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p38_10.signs i (model_Hlawka330_advB3Span2Cap64p38_10.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p38_10 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p38_10,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p38_10 valid_Hlawka330_advB3Span2Cap64p38_10
private def cap_Hlawka330_advB3Span2Cap64p38_11_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(246017/625000:ℚ),(21276947/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p38_11_2_valid : cap_Hlawka330_advB3Span2Cap64p38_11_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p38_11_2) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p38_11 : ChartReplay 64 9 3 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 64110831850866042021189949464503731540241024932869849323233309934954537748555098261655184029461355534021366029114954744472745449072855449049791043837615626227107944292851965959904012877708230962344209358502487378327784229037924820449 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p38_0_5,cap_Hlawka330_advB3Span2Cap64p38_0_0,cap_Hlawka330_advB3Span2Cap64p38_11_2]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p38_11_0 : ReplayLeaf 9 3 := (decodeReplayLeaf 16 2894627991374636731161102395239308976343775042116649558636592953337140969052290807591689018370449252677294512066020388718903077584430992956746394726667850686889967083358352328464456387217087926955179712712640283770445826920548476938289419249455234 (-1093201077144407236527/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p38_11_1 : ReplayLeaf 9 3 := (decodeReplayLeaf 16 2603774645621075216695688643109530752962365294142400346395013300775070696855271694123961377962433558433925800215316103596066659330999974218059571020597795200577076981580334875533559674726672434524771469260816591971847268339674321758487587135500417 (-56292928204718994621/12500000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p38_11 : ChartTree 9 3 :=
  .split 2 false
    (.leaf leaf_Hlawka330_advB3Span2Cap64p38_11_0)
    (.leaf leaf_Hlawka330_advB3Span2Cap64p38_11_1)

private theorem support_Hlawka330_advB3Span2Cap64p38_11 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p38_11.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p38_11_0_valid : leaf_Hlawka330_advB3Span2Cap64p38_11_0.Valid model_Hlawka330_advB3Span2Cap64p38_11 ((tailRatioRanges (1:ℚ)).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_11) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p38_11_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p38_11_1_valid : leaf_Hlawka330_advB3Span2Cap64p38_11_1.Valid model_Hlawka330_advB3Span2Cap64p38_11 ((tailRatioRanges (1:ℚ)).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_11) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p38_11_1 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p38_11 : tree_Hlawka330_advB3Span2Cap64p38_11.Valid model_Hlawka330_advB3Span2Cap64p38_11 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_Hlawka330_advB3Span2Cap64p38_11_0_valid,leaf_Hlawka330_advB3Span2Cap64p38_11_1_valid⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_11 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![false,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p38_11.orders model_Hlawka330_advB3Span2Cap64p38_11.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p38_11,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p38_11.orders model_Hlawka330_advB3Span2Cap64p38_11.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p38_11.orders model_Hlawka330_advB3Span2Cap64p38_11.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p38_11.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p38_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p38_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p38_11_2_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p38_11.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p38_11.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p38_11,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p38_11.signs i (model_Hlawka330_advB3Span2Cap64p38_11.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p38_11 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p38_11,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p38_11 valid_Hlawka330_advB3Span2Cap64p38_11

private def model_Hlawka330_advB3Span2Cap64p38_12 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 175204799074349348629481728734763096114915306955247861677685154885204325707968 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p38_12_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 15 676823489486168007360410554466605436095905694447470160273567688277778661586252792266753656056361654169197497639191448145641835992494462278659703684360061723739307709150438723424401383608468087318875003404751302009990869825851170816 (-109044753570878680209/25000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p38_12 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p38_12_0

private theorem support_Hlawka330_advB3Span2Cap64p38_12 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p38_12.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p38_12_0_valid : leaf_Hlawka330_advB3Span2Cap64p38_12_0.Valid model_Hlawka330_advB3Span2Cap64p38_12 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_12) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p38_12_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p38_12 : tree_Hlawka330_advB3Span2Cap64p38_12.Valid model_Hlawka330_advB3Span2Cap64p38_12 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p38_12_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_12 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![false,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p38_12.orders model_Hlawka330_advB3Span2Cap64p38_12.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p38_12,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p38_12.orders model_Hlawka330_advB3Span2Cap64p38_12.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p38_12.orders model_Hlawka330_advB3Span2Cap64p38_12.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p38_12.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p38_12.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p38_12.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p38_12,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p38_12.signs i (model_Hlawka330_advB3Span2Cap64p38_12.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p38_12 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p38_12,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p38_12 valid_Hlawka330_advB3Span2Cap64p38_12

private def model_Hlawka330_advB3Span2Cap64p38_13 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 3451428295599536943458277078747835896478634263580067 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p38_13_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 2769783512508838288298108129068613734012520197655168566414005269186799520839103691573020655939403332924848299519016652981871982848384190390100511249633142956152480078633895892196034826626508984394011609957647213152925374948422461549072369546792960 (-34465320497972873493/7812500000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p38_13 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p38_13_0

private theorem support_Hlawka330_advB3Span2Cap64p38_13 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p38_13.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p38_13_0_valid : leaf_Hlawka330_advB3Span2Cap64p38_13_0.Valid model_Hlawka330_advB3Span2Cap64p38_13 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_13) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p38_13_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p38_13 : tree_Hlawka330_advB3Span2Cap64p38_13.Valid model_Hlawka330_advB3Span2Cap64p38_13 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p38_13_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_13 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p38_13.orders model_Hlawka330_advB3Span2Cap64p38_13.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p38_13,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p38_13.orders model_Hlawka330_advB3Span2Cap64p38_13.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p38_13.orders model_Hlawka330_advB3Span2Cap64p38_13.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p38_13.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p38_13.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p38_13.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p38_13,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p38_13.signs i (model_Hlawka330_advB3Span2Cap64p38_13.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p38_13 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p38_13,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p38_13 valid_Hlawka330_advB3Span2Cap64p38_13

private def model_Hlawka330_advB3Span2Cap64p38_14 : ChartReplay 64 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 43373655391231105843640977 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p38_14_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 15 802148747421631245316557008344485451245011787277681142346948383849437632369790421799787355726678656979580333549177290268601564940367629893745056721464479296525718506350502811338950683883023788525661739439132084495588129735265296418 (-104020609267376095887/25000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p38_14 : ChartTree 1 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p38_14_0

private theorem support_Hlawka330_advB3Span2Cap64p38_14 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p38_14.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p38_14_0_valid : leaf_Hlawka330_advB3Span2Cap64p38_14_0.Valid model_Hlawka330_advB3Span2Cap64p38_14 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_14) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p38_14_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p38_14 : tree_Hlawka330_advB3Span2Cap64p38_14.Valid model_Hlawka330_advB3Span2Cap64p38_14 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p38_14_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_14 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p38_14.orders model_Hlawka330_advB3Span2Cap64p38_14.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p38_14,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p38_14.orders model_Hlawka330_advB3Span2Cap64p38_14.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p38_14.orders model_Hlawka330_advB3Span2Cap64p38_14.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p38_14.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p38_14.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p38_14.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p38_14,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p38_14.signs i (model_Hlawka330_advB3Span2Cap64p38_14.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p38_14 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p38_14,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p38_14 valid_Hlawka330_advB3Span2Cap64p38_14

private def model_Hlawka330_advB3Span2Cap64p38_15 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 3571492116280126489962890441498661520066512496287208 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p38_15_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 14 172060554325194330270989966249703839658720708055623998325495190845907898021323827784583375161763314287276913947926191630375151545332309099625965704308464350535227498919893215098118639336492026743655540256441014673451 (-1004860040133570213/250000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p38_15 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p38_15_0

private theorem support_Hlawka330_advB3Span2Cap64p38_15 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p38_15.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p38_15_0_valid : leaf_Hlawka330_advB3Span2Cap64p38_15_0.Valid model_Hlawka330_advB3Span2Cap64p38_15 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_15) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p38_15_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p38_15 : tree_Hlawka330_advB3Span2Cap64p38_15.Valid model_Hlawka330_advB3Span2Cap64p38_15 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p38_15_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_15 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p38_15.orders model_Hlawka330_advB3Span2Cap64p38_15.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p38_15,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p38_15.orders model_Hlawka330_advB3Span2Cap64p38_15.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p38_15.orders model_Hlawka330_advB3Span2Cap64p38_15.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p38_15.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p38_15.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p38_15.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p38_15,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p38_15.signs i (model_Hlawka330_advB3Span2Cap64p38_15.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p38_15 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p38_15,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p38_15 valid_Hlawka330_advB3Span2Cap64p38_15

private def model_Hlawka330_advB3Span2Cap64p38_16 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 70064661289333648898185302919544583103069138663737875002223893308415105945272 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p38_16_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3398132600316914803738962100805827753395208101997414872460092577562278542844786986803304905230684270530415014851867319211239747314595085042539429030206136740619964778216432988780688509096547458467823476818740803692619607987256729619084973267460130 (-205903133257153504113/50000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p38_16 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p38_16_0

private theorem support_Hlawka330_advB3Span2Cap64p38_16 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p38_16.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p38_16_0_valid : leaf_Hlawka330_advB3Span2Cap64p38_16_0.Valid model_Hlawka330_advB3Span2Cap64p38_16 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_16) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p38_16_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p38_16 : tree_Hlawka330_advB3Span2Cap64p38_16.Valid model_Hlawka330_advB3Span2Cap64p38_16 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p38_16_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_16 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p38_16.orders model_Hlawka330_advB3Span2Cap64p38_16.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p38_16,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p38_16.orders model_Hlawka330_advB3Span2Cap64p38_16.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p38_16.orders model_Hlawka330_advB3Span2Cap64p38_16.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p38_16.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p38_16.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p38_16.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p38_16,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p38_16.signs i (model_Hlawka330_advB3Span2Cap64p38_16.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p38_16 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p38_16,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p38_16 valid_Hlawka330_advB3Span2Cap64p38_16

private def model_Hlawka330_advB3Span2Cap64p38_17 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 21380055115847895981274712771795490370360775445014060865522753701052836110437784355610699551157075281107 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p38_17_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 2772271515394105119909221762873202188605051652404789098701310968604020957262456838517280308875602848090025181476628952692619852350819023031045102379931055411244377861265884372604269351335600083125155574710559492328247384614069148912768892227846178 (-1125722222788376103003/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p38_17 : ChartTree 4 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p38_17_0

private theorem support_Hlawka330_advB3Span2Cap64p38_17 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p38_17.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p38_17_0_valid : leaf_Hlawka330_advB3Span2Cap64p38_17_0.Valid model_Hlawka330_advB3Span2Cap64p38_17 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_17) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p38_17_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p38_17 : tree_Hlawka330_advB3Span2Cap64p38_17.Valid model_Hlawka330_advB3Span2Cap64p38_17 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p38_17_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_17 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p38_17.orders model_Hlawka330_advB3Span2Cap64p38_17.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p38_17,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p38_17.orders model_Hlawka330_advB3Span2Cap64p38_17.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p38_17.orders model_Hlawka330_advB3Span2Cap64p38_17.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p38_17.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p38_17.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p38_17.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p38_17,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p38_17.signs i (model_Hlawka330_advB3Span2Cap64p38_17.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p38_17 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p38_17,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p38_17 valid_Hlawka330_advB3Span2Cap64p38_17
private def model_Hlawka330_advB3Span2Cap64p38_18 : ChartReplay 64 19 5 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 279927979864482236228771393111958654013194569255697260607894265986290512766590322412971220951031270323348110494015711767195835793740795566769025058862449130924776614792347638706424556742427179393364348440759847009327125985796742212344419546562278868573000674360267859697958023086752279104123201330200798313090208729166118802358528763957640198995444934797857645725749136768044566868551430642764113024384430419707628625273967893661744015115826975472213483542929719236154044368259435240271341210 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p38_0_0,cap_Hlawka330_advB3Span2Cap64p38_0_5,cap_Hlawka330_advB3Span2Cap64p38_0_1,cap_Hlawka330_advB3Span2Cap64p38_11_2,cap_Hlawka330_advB3Span2Cap64p38_0_2]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p38_18_0 : ReplayLeaf 19 5 := (decodeReplayLeaf 16 3249255034619133735882527423039165757211665913517246666771826528030742476868298229334631354306277034514220611354057888754421539066875422646933302976283619112684027756165796262070712469938854563812470518027025042868464070816944810474741120712614018 (-276338581322455859037/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p38_18_1 : ReplayLeaf 19 5 := (decodeReplayLeaf 16 3551617998410198138493117964346909060645454996504880462908682727251092403190160644759831190927976644074780683028660965518399149004805561717432554341409577428771472039694267485302021933108979183781995229742986920259006323306500704063324799562940545 (-664852919061157137/156250000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p38_18_2 : ReplayLeaf 19 5 := (decodeReplayLeaf 16 2564562631387515799604991064175311227431780568674013081956688090755557017672073692264815883454394719045093199075425120211541047510693201003833032144325506312109406588013232289711977655424235015175370797416217291684766796461906300923025403342827650 (-553454906399587788801/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p38_18_3 : ReplayLeaf 19 5 := (decodeReplayLeaf 16 2411947799881693426253194667764340697654126568302278118273191679908947508259739417028459059501216894190834619381847861762983742567903468851590261948261378353514013696191083665485547764918941476553352470158753117421326895451139282786088956409950338 (-1116491808021770798373/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p38_18_4 : ReplayLeaf 19 5 := (decodeReplayLeaf 16 1383383391841049041484954921968890941334792723187564568001219600960571239222825186801605335356903677587470482525518119379536436893319352858933587375526608010006431045717904269317143430133472283484961548916116235995658758005930402560762559771537538 (-556978870036933565499/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p38_18 : ChartTree 19 5 :=
  .split 2 false
    (.leaf leaf_Hlawka330_advB3Span2Cap64p38_18_0)
    (.split 1 false
      (.leaf leaf_Hlawka330_advB3Span2Cap64p38_18_1)
      (.split 1 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p38_18_2)
        (.split 2 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p38_18_3)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p38_18_4))))

private theorem support_Hlawka330_advB3Span2Cap64p38_18 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p38_18.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p38_18_0_valid : leaf_Hlawka330_advB3Span2Cap64p38_18_0.Valid model_Hlawka330_advB3Span2Cap64p38_18 ((tailRatioRanges (1:ℚ)).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_18) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p38_18_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p38_18_1_valid : leaf_Hlawka330_advB3Span2Cap64p38_18_1.Valid model_Hlawka330_advB3Span2Cap64p38_18 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_18) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p38_18_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p38_18_2_valid : leaf_Hlawka330_advB3Span2Cap64p38_18_2.Valid model_Hlawka330_advB3Span2Cap64p38_18 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_18) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p38_18_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p38_18_3_valid : leaf_Hlawka330_advB3Span2Cap64p38_18_3.Valid model_Hlawka330_advB3Span2Cap64p38_18 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_18) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p38_18_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p38_18_4_valid : leaf_Hlawka330_advB3Span2Cap64p38_18_4.Valid model_Hlawka330_advB3Span2Cap64p38_18 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_18) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p38_18_4 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p38_18 : tree_Hlawka330_advB3Span2Cap64p38_18.Valid model_Hlawka330_advB3Span2Cap64p38_18 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_Hlawka330_advB3Span2Cap64p38_18_0_valid,⟨leaf_Hlawka330_advB3Span2Cap64p38_18_1_valid,⟨leaf_Hlawka330_advB3Span2Cap64p38_18_2_valid,⟨leaf_Hlawka330_advB3Span2Cap64p38_18_3_valid,leaf_Hlawka330_advB3Span2Cap64p38_18_4_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_18 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p38_18.orders model_Hlawka330_advB3Span2Cap64p38_18.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p38_18,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p38_18.orders model_Hlawka330_advB3Span2Cap64p38_18.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p38_18.orders model_Hlawka330_advB3Span2Cap64p38_18.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p38_18.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p38_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p38_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p38_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p38_11_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p38_0_2_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p38_18.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p38_18.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p38_18,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p38_18.signs i (model_Hlawka330_advB3Span2Cap64p38_18.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p38_18 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p38_18,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p38_18 valid_Hlawka330_advB3Span2Cap64p38_18

private def model_Hlawka330_advB3Span2Cap64p38_19 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 3517520727275816221064706842091839194331713589649812 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p38_19_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 3494787032337391097215387838024291466337980933927982377334982601889883192500326519846225610791194164456076829346912873561059683820092924115920281065535258541548310117498667155830209024276407665863144371858768729349467501620366347063058648459907106 (-1092080188335506124237/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p38_19 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p38_19_0

private theorem support_Hlawka330_advB3Span2Cap64p38_19 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p38_19.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p38_19_0_valid : leaf_Hlawka330_advB3Span2Cap64p38_19_0.Valid model_Hlawka330_advB3Span2Cap64p38_19 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_19) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p38_19_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p38_19 : tree_Hlawka330_advB3Span2Cap64p38_19.Valid model_Hlawka330_advB3Span2Cap64p38_19 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p38_19_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_19 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p38_19.orders model_Hlawka330_advB3Span2Cap64p38_19.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p38_19,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p38_19.orders model_Hlawka330_advB3Span2Cap64p38_19.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p38_19.orders model_Hlawka330_advB3Span2Cap64p38_19.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p38_19.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p38_19.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p38_19.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p38_19,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p38_19.signs i (model_Hlawka330_advB3Span2Cap64p38_19.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p38_19 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p38_19,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p38_19 valid_Hlawka330_advB3Span2Cap64p38_19

private def model_Hlawka330_advB3Span2Cap64p38_20 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 2196250693023391989346889071260676574158355023914220 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p38_20_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 809547375537364705830014692238378687239131529142888544140613197293000405305049562087895189968187674785951722818051253770617813015331944740736446107247405244642590814556554397982537368281556436646960625196456187216191104442856816674 (-52490022009992103/12500000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p38_20 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p38_20_0

private theorem support_Hlawka330_advB3Span2Cap64p38_20 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p38_20.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p38_20_0_valid : leaf_Hlawka330_advB3Span2Cap64p38_20_0.Valid model_Hlawka330_advB3Span2Cap64p38_20 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_20) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p38_20_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p38_20 : tree_Hlawka330_advB3Span2Cap64p38_20.Valid model_Hlawka330_advB3Span2Cap64p38_20 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p38_20_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_20 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p38_20.orders model_Hlawka330_advB3Span2Cap64p38_20.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p38_20,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p38_20.orders model_Hlawka330_advB3Span2Cap64p38_20.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p38_20.orders model_Hlawka330_advB3Span2Cap64p38_20.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p38_20.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p38_20.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p38_20.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p38_20,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p38_20.signs i (model_Hlawka330_advB3Span2Cap64p38_20.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p38_20 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p38_20,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p38_20 valid_Hlawka330_advB3Span2Cap64p38_20

private def model_Hlawka330_advB3Span2Cap64p38_21 : ChartReplay 64 6 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 55164302196628258274919220501184805857164809051750068651623597982146725677051908190863890440432648982165347948474732176545513111700072879410310725625866980 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p38_21_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 2621924850672717382755199217031423347463321111592537301579772378215168057086947552688971503315815068226537753189498711130607207510169333781723488981801110358756265893992710007396484149561618089541684392540397476695918930553835384634294397417402368 (-139048383057029146593/31250000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p38_21 : ChartTree 6 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p38_21_0

private theorem support_Hlawka330_advB3Span2Cap64p38_21 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p38_21.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p38_21_0_valid : leaf_Hlawka330_advB3Span2Cap64p38_21_0.Valid model_Hlawka330_advB3Span2Cap64p38_21 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_21) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p38_21_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p38_21 : tree_Hlawka330_advB3Span2Cap64p38_21.Valid model_Hlawka330_advB3Span2Cap64p38_21 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p38_21_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_21 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p38_21.orders model_Hlawka330_advB3Span2Cap64p38_21.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p38_21,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p38_21.orders model_Hlawka330_advB3Span2Cap64p38_21.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p38_21.orders model_Hlawka330_advB3Span2Cap64p38_21.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p38_21.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p38_21.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p38_21.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p38_21,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p38_21.signs i (model_Hlawka330_advB3Span2Cap64p38_21.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p38_21 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p38_21,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p38_21 valid_Hlawka330_advB3Span2Cap64p38_21

private def model_Hlawka330_advB3Span2Cap64p38_22 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 2269569710408156140320232708358246703402234870246604 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p38_22_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 651591566561818672925543631493203163938327624104491372920815841758526716619501684501560054344564991322624672432096235944360915508976920077692543725596236521724310236031726106976427947224583867136895286897723761440532988197788332032 (-110378026053731789403/25000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p38_22 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p38_22_0

private theorem support_Hlawka330_advB3Span2Cap64p38_22 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p38_22.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p38_22_0_valid : leaf_Hlawka330_advB3Span2Cap64p38_22_0.Valid model_Hlawka330_advB3Span2Cap64p38_22 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_22) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p38_22_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p38_22 : tree_Hlawka330_advB3Span2Cap64p38_22.Valid model_Hlawka330_advB3Span2Cap64p38_22 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p38_22_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_22 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p38_22.orders model_Hlawka330_advB3Span2Cap64p38_22.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p38_22,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p38_22.orders model_Hlawka330_advB3Span2Cap64p38_22.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p38_22.orders model_Hlawka330_advB3Span2Cap64p38_22.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p38_22.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p38_22.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p38_22.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p38_22,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p38_22.signs i (model_Hlawka330_advB3Span2Cap64p38_22.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p38_22 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p38_22,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p38_22 valid_Hlawka330_advB3Span2Cap64p38_22

private def model_Hlawka330_advB3Span2Cap64p38_23 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 1827175163625331039729844200426947755200489491979929 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p38_23_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 2746783420928392721865344170549396226630932491884066550047809138699262457947900503547851799179978183304443128139720818967484415481120630948626698456856420271574573671816981946005698687771522621763623187403524136674833957118303119966965614962229283 (-564844871812793523297/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p38_23 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p38_23_0

private theorem support_Hlawka330_advB3Span2Cap64p38_23 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p38_23.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p38_23_0_valid : leaf_Hlawka330_advB3Span2Cap64p38_23_0.Valid model_Hlawka330_advB3Span2Cap64p38_23 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_23) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p38_23_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p38_23 : tree_Hlawka330_advB3Span2Cap64p38_23.Valid model_Hlawka330_advB3Span2Cap64p38_23 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p38_23_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_23 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p38_23.orders model_Hlawka330_advB3Span2Cap64p38_23.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p38_23,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p38_23.orders model_Hlawka330_advB3Span2Cap64p38_23.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p38_23.orders model_Hlawka330_advB3Span2Cap64p38_23.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p38_23.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p38_23.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p38_23.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p38_23,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p38_23.signs i (model_Hlawka330_advB3Span2Cap64p38_23.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p38_23 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p38_23,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p38_23 valid_Hlawka330_advB3Span2Cap64p38_23

private def model_Hlawka330_advB3Span2Cap64p38_24 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 1827175163625331039729844200426947755200489491979929 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p38_24_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 2746783420928392721865344170549396226630932491868903326275615717983444266281747996977441417882613911457226162309641513595809573886316788274044738815324251030132931909745549632769327918051638126180274596968010452593717010604553759767962107995779106 (-1129689751757924016081/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p38_24 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p38_24_0

private theorem support_Hlawka330_advB3Span2Cap64p38_24 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p38_24.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p38_24_0_valid : leaf_Hlawka330_advB3Span2Cap64p38_24_0.Valid model_Hlawka330_advB3Span2Cap64p38_24 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_24) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p38_24_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p38_24 : tree_Hlawka330_advB3Span2Cap64p38_24.Valid model_Hlawka330_advB3Span2Cap64p38_24 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p38_24_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_24 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p38_24.orders model_Hlawka330_advB3Span2Cap64p38_24.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p38_24,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p38_24.orders model_Hlawka330_advB3Span2Cap64p38_24.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p38_24.orders model_Hlawka330_advB3Span2Cap64p38_24.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p38_24.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p38_24.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p38_24.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p38_24,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p38_24.signs i (model_Hlawka330_advB3Span2Cap64p38_24.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p38_24 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p38_24,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p38_24 valid_Hlawka330_advB3Span2Cap64p38_24

private def model_Hlawka330_advB3Span2Cap64p38_25 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 905564522556740830087476088823431468942376252458612 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p38_25_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 3515003149751313623912613276151607034055011469365686414740035697273741926656559741805446808422340199291247075206526237645018204709450271437153831093445717677184331189515113449133156517967969193864948343091274216067601198092729312967732029685157922 (-202423264421180174301/50000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p38_25 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p38_25_0

private theorem support_Hlawka330_advB3Span2Cap64p38_25 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p38_25.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p38_25_0_valid : leaf_Hlawka330_advB3Span2Cap64p38_25_0.Valid model_Hlawka330_advB3Span2Cap64p38_25 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_25) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p38_25_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p38_25 : tree_Hlawka330_advB3Span2Cap64p38_25.Valid model_Hlawka330_advB3Span2Cap64p38_25 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p38_25_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_25 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p38_25.orders model_Hlawka330_advB3Span2Cap64p38_25.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p38_25,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p38_25.orders model_Hlawka330_advB3Span2Cap64p38_25.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p38_25.orders model_Hlawka330_advB3Span2Cap64p38_25.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p38_25.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p38_25.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p38_25.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p38_25,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p38_25.signs i (model_Hlawka330_advB3Span2Cap64p38_25.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p38_25 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p38_25,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p38_25 valid_Hlawka330_advB3Span2Cap64p38_25

private def model_Hlawka330_advB3Span2Cap64p38_26 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 905564522556740830087476088823431468942376252458612 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p38_26_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 3502654143303208396741072216980143175118812999199823001842472279384687634765461085038699465899142960221723669226397446703559376227488691577100246601295327754288142557319762740092923463425414227385462577085580322380058230321980632318951214953381922 (-1008560544451099871529/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p38_26 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p38_26_0

private theorem support_Hlawka330_advB3Span2Cap64p38_26 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p38_26.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p38_26_0_valid : leaf_Hlawka330_advB3Span2Cap64p38_26_0.Valid model_Hlawka330_advB3Span2Cap64p38_26 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_26) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p38_26_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p38_26 : tree_Hlawka330_advB3Span2Cap64p38_26.Valid model_Hlawka330_advB3Span2Cap64p38_26 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p38_26_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_26 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p38_26.orders model_Hlawka330_advB3Span2Cap64p38_26.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p38_26,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p38_26.orders model_Hlawka330_advB3Span2Cap64p38_26.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p38_26.orders model_Hlawka330_advB3Span2Cap64p38_26.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p38_26.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p38_26.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p38_26.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p38_26,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p38_26.signs i (model_Hlawka330_advB3Span2Cap64p38_26.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p38_26 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p38_26,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p38_26 valid_Hlawka330_advB3Span2Cap64p38_26

private def model_Hlawka330_advB3Span2Cap64p38_27 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 68763526818517928252071876997259411569742630076298772197674997904081861907508 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p38_27_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3608140542768553563685839580021369884568118082379977154504895370266860029622924999740361638403741695096907858611905042036142253803225976509471138073106872640782272734674276716035726522609928067052154150256525577037752495315797653622948995548577826 (-207854960807771157/50000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p38_27 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p38_27_0

private theorem support_Hlawka330_advB3Span2Cap64p38_27 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p38_27.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p38_27_0_valid : leaf_Hlawka330_advB3Span2Cap64p38_27_0.Valid model_Hlawka330_advB3Span2Cap64p38_27 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_27) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p38_27_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p38_27 : tree_Hlawka330_advB3Span2Cap64p38_27.Valid model_Hlawka330_advB3Span2Cap64p38_27 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p38_27_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_27 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p38_27.orders model_Hlawka330_advB3Span2Cap64p38_27.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p38_27,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p38_27.orders model_Hlawka330_advB3Span2Cap64p38_27.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p38_27.orders model_Hlawka330_advB3Span2Cap64p38_27.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p38_27.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p38_27.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p38_27.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p38_27,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p38_27.signs i (model_Hlawka330_advB3Span2Cap64p38_27.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p38_27 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p38_27,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p38_27 valid_Hlawka330_advB3Span2Cap64p38_27

private def model_Hlawka330_advB3Span2Cap64p38_28 : ChartReplay 64 5 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 795294907313645954210792372639096328042055265173428066665564924773624150656459824115024463126115220906384986229431563241389109212 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p38_28_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 16 2837827760680855430296722797556901438354546734565311981274829285609473833288068384333983053104148569425658402509786578230729190355782517279677080275049378111572999432951564382733035606305691342538821045189449932806051427749000775463630593994547200 (-1078717357151550549/250000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p38_28 : ChartTree 5 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p38_28_0

private theorem support_Hlawka330_advB3Span2Cap64p38_28 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p38_28.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p38_28_0_valid : leaf_Hlawka330_advB3Span2Cap64p38_28_0.Valid model_Hlawka330_advB3Span2Cap64p38_28 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_28) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p38_28_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p38_28 : tree_Hlawka330_advB3Span2Cap64p38_28.Valid model_Hlawka330_advB3Span2Cap64p38_28 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p38_28_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_28 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p38_28.orders model_Hlawka330_advB3Span2Cap64p38_28.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p38_28,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p38_28.orders model_Hlawka330_advB3Span2Cap64p38_28.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p38_28.orders model_Hlawka330_advB3Span2Cap64p38_28.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p38_28.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p38_28.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p38_28.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p38_28,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p38_28.signs i (model_Hlawka330_advB3Span2Cap64p38_28.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p38_28 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p38_28,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p38_28 valid_Hlawka330_advB3Span2Cap64p38_28

private def model_Hlawka330_advB3Span2Cap64p38_29 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 68860521463378227823551160187288829572037085530088483375456531879752432182045 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p38_29_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 2885684881673575586030957455099528130368692186226523530623396396590379867780666663657906667042246472627804207176389324056548013070734851390817722348559572723750687910430731720688434722386118803860623333006740878571813461034530102563970960365572096 (-1120164888635194264137/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p38_29 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p38_29_0

private theorem support_Hlawka330_advB3Span2Cap64p38_29 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p38_29.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p38_29_0_valid : leaf_Hlawka330_advB3Span2Cap64p38_29_0.Valid model_Hlawka330_advB3Span2Cap64p38_29 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_29) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p38_29_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p38_29 : tree_Hlawka330_advB3Span2Cap64p38_29.Valid model_Hlawka330_advB3Span2Cap64p38_29 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p38_29_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_29 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p38_29.orders model_Hlawka330_advB3Span2Cap64p38_29.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p38_29,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p38_29.orders model_Hlawka330_advB3Span2Cap64p38_29.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p38_29.orders model_Hlawka330_advB3Span2Cap64p38_29.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p38_29.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p38_29.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p38_29.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p38_29,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p38_29.signs i (model_Hlawka330_advB3Span2Cap64p38_29.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p38_29 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p38_29,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p38_29 valid_Hlawka330_advB3Span2Cap64p38_29

private def model_Hlawka330_advB3Span2Cap64p38_30 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 5321890350845293913131491565718735595913209423190118403085839942844673981366748807532681602271081358424 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p38_30_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 3553413465483976476791397082442050959433236819773079561896696883646820805476014150038614950846381215398174131183241129313043119104911856532819166992014579370034639931331205175751895142115293612894935426898488656682847839846213256704529843502247971 (-268978606568831620611/62500000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p38_30 : ChartTree 4 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p38_30_0

private theorem support_Hlawka330_advB3Span2Cap64p38_30 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p38_30.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p38_30_0_valid : leaf_Hlawka330_advB3Span2Cap64p38_30_0.Valid model_Hlawka330_advB3Span2Cap64p38_30 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_30) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p38_30_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p38_30 : tree_Hlawka330_advB3Span2Cap64p38_30.Valid model_Hlawka330_advB3Span2Cap64p38_30 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p38_30_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_30 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p38_30.orders model_Hlawka330_advB3Span2Cap64p38_30.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p38_30,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p38_30.orders model_Hlawka330_advB3Span2Cap64p38_30.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p38_30.orders model_Hlawka330_advB3Span2Cap64p38_30.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p38_30.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p38_30.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p38_30.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p38_30,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p38_30.signs i (model_Hlawka330_advB3Span2Cap64p38_30.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p38_30 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p38_30,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p38_30 valid_Hlawka330_advB3Span2Cap64p38_30

private def model_Hlawka330_advB3Span2Cap64p38_31 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 2230708208832670093887333009291554636663357382186884 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p38_31_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 3369861886125113402186829572956188850234675508201749531656432407930166969859674411845417255300130933525152898210023246031492087066297710700034145999208084431360148292683804540080719388157903037574651819021291518765451501153446022265195959446929451 (-109149633693503157/25000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p38_31 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p38_31_0

private theorem support_Hlawka330_advB3Span2Cap64p38_31 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p38_31.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p38_31_0_valid : leaf_Hlawka330_advB3Span2Cap64p38_31_0.Valid model_Hlawka330_advB3Span2Cap64p38_31 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_31) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p38_31_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p38_31 : tree_Hlawka330_advB3Span2Cap64p38_31.Valid model_Hlawka330_advB3Span2Cap64p38_31 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p38_31_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_31 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p38_31.orders model_Hlawka330_advB3Span2Cap64p38_31.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p38_31,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p38_31.orders model_Hlawka330_advB3Span2Cap64p38_31.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p38_31.orders model_Hlawka330_advB3Span2Cap64p38_31.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p38_31.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p38_31.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p38_31.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p38_31,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p38_31.signs i (model_Hlawka330_advB3Span2Cap64p38_31.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p38_31 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p38_31,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p38_31 valid_Hlawka330_advB3Span2Cap64p38_31

private def model_Hlawka330_advB3Span2Cap64p38_32 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 172301113352711351373430077071067052845479313553584470003685283061733873976920 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p38_32_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 2860141124915508145264810490025351677435472053001720176948419435058841180674354296137384162999582759093918602386355230833519590952598187711777915488242947473664780503885537982375729097904108813468526497672413231526326912174629657978627507939328034 (-538963123491937948653/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p38_32 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p38_32_0

private theorem support_Hlawka330_advB3Span2Cap64p38_32 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p38_32.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p38_32_0_valid : leaf_Hlawka330_advB3Span2Cap64p38_32_0.Valid model_Hlawka330_advB3Span2Cap64p38_32 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_32) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p38_32_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p38_32 : tree_Hlawka330_advB3Span2Cap64p38_32.Valid model_Hlawka330_advB3Span2Cap64p38_32 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p38_32_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_32 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p38_32.orders model_Hlawka330_advB3Span2Cap64p38_32.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p38_32,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p38_32.orders model_Hlawka330_advB3Span2Cap64p38_32.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p38_32.orders model_Hlawka330_advB3Span2Cap64p38_32.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p38_32.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p38_32.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p38_32.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p38_32,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p38_32.signs i (model_Hlawka330_advB3Span2Cap64p38_32.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p38_32 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p38_32,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p38_32 valid_Hlawka330_advB3Span2Cap64p38_32

private def model_Hlawka330_advB3Span2Cap64p38_33 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 70064661289333648456094963536099570090662340164472929473808010362264123328116 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p38_33_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3398132600316914803738962100805805787163999200988697995401158285744468129533972720783549075396314579620785819012595596938295623202286359389315748007120343311997945882711235392491219120347049106760160993033797655823320391269650213387086580305911842 (-205903132511449504113/50000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p38_33 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p38_33_0

private theorem support_Hlawka330_advB3Span2Cap64p38_33 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p38_33.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p38_33_0_valid : leaf_Hlawka330_advB3Span2Cap64p38_33_0.Valid model_Hlawka330_advB3Span2Cap64p38_33 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_33) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p38_33_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p38_33 : tree_Hlawka330_advB3Span2Cap64p38_33.Valid model_Hlawka330_advB3Span2Cap64p38_33 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p38_33_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_33 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p38_33.orders model_Hlawka330_advB3Span2Cap64p38_33.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p38_33,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p38_33.orders model_Hlawka330_advB3Span2Cap64p38_33.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p38_33.orders model_Hlawka330_advB3Span2Cap64p38_33.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p38_33.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p38_33.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p38_33.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p38_33,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p38_33.signs i (model_Hlawka330_advB3Span2Cap64p38_33.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p38_33 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p38_33,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p38_33 valid_Hlawka330_advB3Span2Cap64p38_33

private def model_Hlawka330_advB3Span2Cap64p38_34 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 71404254016087004447077136134833318714117608854156573879616657324038019968724 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p38_34_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3358783865740549277051111633011462325496171929749140313273044986469968190325558756659918859126839847127391732010146860611137606153180173698567650683360109731086278851831280630874246147117100487705712213963815167451475019163292219383854867019726882 (-1000816563641150913/250000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p38_34 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p38_34_0

private theorem support_Hlawka330_advB3Span2Cap64p38_34 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p38_34.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p38_34_0_valid : leaf_Hlawka330_advB3Span2Cap64p38_34_0.Valid model_Hlawka330_advB3Span2Cap64p38_34 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_34) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p38_34_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p38_34 : tree_Hlawka330_advB3Span2Cap64p38_34.Valid model_Hlawka330_advB3Span2Cap64p38_34 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p38_34_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_34 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p38_34.orders model_Hlawka330_advB3Span2Cap64p38_34.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p38_34,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p38_34.orders model_Hlawka330_advB3Span2Cap64p38_34.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p38_34.orders model_Hlawka330_advB3Span2Cap64p38_34.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p38_34.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p38_34.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p38_34.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p38_34,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p38_34.signs i (model_Hlawka330_advB3Span2Cap64p38_34.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p38_34 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p38_34,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p38_34 valid_Hlawka330_advB3Span2Cap64p38_34

private def model_Hlawka330_advB3Span2Cap64p38_35 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 2232333772055321222358108153646488818612070748551788 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p38_35_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 841400549727110572545171848973267251987651073736796855552818720670378152007532074705416673977275972742975638386544959808215413796173827417323199522869201497938711545755287657767884163759456528677974678984209830168177455726244519970 (-1091106816521952733683/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p38_35 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p38_35_0

private theorem support_Hlawka330_advB3Span2Cap64p38_35 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p38_35.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p38_35_0_valid : leaf_Hlawka330_advB3Span2Cap64p38_35_0.Valid model_Hlawka330_advB3Span2Cap64p38_35 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_35) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p38_35_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p38_35 : tree_Hlawka330_advB3Span2Cap64p38_35.Valid model_Hlawka330_advB3Span2Cap64p38_35 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p38_35_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_35 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p38_35.orders model_Hlawka330_advB3Span2Cap64p38_35.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p38_35,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p38_35.orders model_Hlawka330_advB3Span2Cap64p38_35.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p38_35.orders model_Hlawka330_advB3Span2Cap64p38_35.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p38_35.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p38_35.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p38_35.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p38_35,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p38_35.signs i (model_Hlawka330_advB3Span2Cap64p38_35.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p38_35 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p38_35,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p38_35 valid_Hlawka330_advB3Span2Cap64p38_35

private def model_Hlawka330_advB3Span2Cap64p38_36 : ChartReplay 64 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 21492432438448671936960120 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p38_36_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 15 692321623147543331344358276308375526517162908448266295591163470369111383243729443210753675315507495443189947308076826788951328073983135327931611633516098207893021440011642250034905789257010919601427771747290226477969953492976365568 (-27386256089584287291/6250000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p38_36 : ChartTree 1 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p38_36_0

private theorem support_Hlawka330_advB3Span2Cap64p38_36 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p38_36.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p38_36_0_valid : leaf_Hlawka330_advB3Span2Cap64p38_36_0.Valid model_Hlawka330_advB3Span2Cap64p38_36 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p38_36) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p38_36_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p38_36 : tree_Hlawka330_advB3Span2Cap64p38_36.Valid model_Hlawka330_advB3Span2Cap64p38_36 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p38_36_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_36 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p38_36.orders model_Hlawka330_advB3Span2Cap64p38_36.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p38_36,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p38_36.orders model_Hlawka330_advB3Span2Cap64p38_36.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p38_36.orders model_Hlawka330_advB3Span2Cap64p38_36.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p38_36.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p38_36.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p38_36.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p38_36,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p38_36.signs i (model_Hlawka330_advB3Span2Cap64p38_36.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p38_36 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p38_36,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p38_36 valid_Hlawka330_advB3Span2Cap64p38_36
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (69/20 : ℝ)≤p) (hb : p≤(7/2 : ℝ))
    (i : Fin 37) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 37 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]]]
    let S : Fin 37 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,false],![false,true,false]],![![true,true,true],![false,true,false],![true,false,true]],![![true,true,true],![false,true,false],![false,false,true]],![![true,true,true],![false,true,false],![true,false,false]],![![true,true,true],![false,true,false],![false,false,false]],![![true,true,true],![false,true,false],![true,true,true]],![![true,true,true],![false,true,false],![true,false,true]],![![true,true,true],![false,true,false],![false,true,true]],![![true,true,true],![false,true,false],![false,false,true]],![![true,true,true],![false,true,false],![true,true,false]],![![true,true,true],![false,true,false],![true,false,false]],![![true,true,true],![false,true,false],![false,true,false]],![![true,true,true],![false,true,false],![false,false,false]],![![true,true,true],![false,true,false],![true,true,true]],![![true,true,true],![false,true,false],![false,true,true]],![![true,true,true],![false,true,false],![true,false,true]],![![true,true,true],![false,true,false],![false,false,true]],![![true,true,true],![false,true,false],![true,true,false]],![![true,true,true],![false,true,false],![false,true,false]],![![true,true,true],![false,true,false],![true,false,false]],![![true,true,true],![false,true,false],![false,false,false]],![![true,true,true],![false,false,false],![true,true,true]],![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![false,false,false],![true,true,true]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,false,false]]]
    OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_4 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_5 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_6 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_7 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_8 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_9 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_10 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_11 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_12 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_13 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_14 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_15 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_16 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_17 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_18 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_19 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_20 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_21 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_22 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_23 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_24 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_25 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_26 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_27 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_28 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_29 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_30 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_31 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_32 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_33 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_34 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_35 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p38_36 p ha hb X h

#print axioms solution
