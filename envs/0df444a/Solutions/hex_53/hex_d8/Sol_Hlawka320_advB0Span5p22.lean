-- Prove2me | solution 1 for Hlawka320.advB0Span5p22
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T14:45:38.60981+00:00
-- url     : https://prove2.me/submissions/01dd1bd6-727d-4a5c-be9a-f24a48ebd57b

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
private def cap_adv320B0Span5p22_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p22_0_0_valid : cap_adv320B0Span5p22_0_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p22_0_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p22_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p22_0_1_valid : cap_adv320B0Span5p22_0_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p22_0_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p22_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(10452569/25000000:ℚ),(3066149/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p22_0_2_valid : cap_adv320B0Span5p22_0_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p22_0_2) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p22_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(4595667/20000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p22_0_3_valid : cap_adv320B0Span5p22_0_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p22_0_3) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p22_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(3066149/50000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p22_0_4_valid : cap_adv320B0Span5p22_0_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p22_0_4) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p22_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(39062500081/39062500000:ℚ),(24185781/100000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p22_0_5_valid : cap_adv320B0Span5p22_0_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p22_0_5) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p22_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(831530256883/1250000000000:ℚ),(9956093/25000000:ℚ),(9956093/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p22_0_6_valid : cap_adv320B0Span5p22_0_6.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p22_0_6) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p22_0_7 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(897194994383/1250000000000:ℚ),(14659007/50000000:ℚ),(9956093/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p22_0_7_valid : cap_adv320B0Span5p22_0_7.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p22_0_7) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p22_0_8 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(581670991047/1000000000000:ℚ),(50330731/100000000:ℚ),(35522297/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p22_0_8_valid : cap_adv320B0Span5p22_0_8.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p22_0_8) (p:=(16/5:ℚ)) (caps:=![⟨(995717297069/2500000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p22_0 : ChartReplay 64 117 9 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 57965708408522584217190435655115098570109431578818783818184449641677314451585780133335230036442960886289570153385364375388989742519700365900198083201493943332852918705428386249172235001427462296385941286235134574407381290994364499079947450002405147170047708866173974566057286316621058018704266677991972765455548081965163027517602158989733126175380583538677459892701843533578426672448506074333984749110223474102238883393303712388123524607846283727216469973354456441734843429580282516960337073416893729286659857911009886267282679839968295846189963101350895606399103278826756628583660408254198808548689843011911739382971076149063320917812725468577117368337631495290879888228245402608840613804218795807154142047769213388156233624307199043878856360837524657628694556884945442485078476980817136227794139236321729483136111725335541896344195287023728107431510603295065690543742384621295576943032191381120488436766002972026499635175647483248889369492050445458462179103573516959133492494918924897178115024613210395726901118682292353136169396742773943291682830320407006989336842241135115074743673278461406938062437580124983912913328683215969920514356550769623676006406907634648563960993053597673377296321593552410526214106234921262431594333289055806754947239679217062913556909085173212682247917940679941982962511711934430627395773173809145137805378512790155742016775857039592180582455418238954095612081619479921276924621816606704271336372992315685025553839995728870049049676143416332980732752757507794832368896033681282971764136248478183305334484738939154368859957742835291319980333430895457501722396183493928206095934821588202011407852657170581234610445141868096303565492698452651195186500653885594588634252368596658845393895437288408825535945467032642247941052580351580916991933202202000706238963129506684002574666394970645760404144463718948514100500202517226339969397526716833616904633195833024124234657166530790893818747436329863940218076064316681969589246099465490387966883875476086003047441374119700452540362727467347512085110819340849533144922660156368323099207685664227824631303229795132018615345750078461622704199818784908298205826783469113562125858452208364001360052309181079474280897417307775584835840518559380659294271970073191612513780162436065546108758350763524282445350481321921932857035294668737469102864267258273739943489154925690893399218851202261477186686587343010391848481168941932379361621722039259902914466186826228027780924511938181666827323070943668128724672336523699562424279757581676264889784425203057781815588507274320545960491075566956334659377675581479161013624023229832382105632069062300895694933373853789413186566151864125953437837794099390528425185474886078774502457453139722991052252607603470009604302319603563196593195920327805701261441446814097120366264241004349229964072502074652455606661292616241292856320136785669131950214168802488450191749045166444984267758032507426160447008261744681779095564543020828253862922498432203393935142677101489581413072954513541070708909029824742716871911094179589016969858 j.val
  caps := ![cap_adv320B0Span5p22_0_0,cap_adv320B0Span5p22_0_1,cap_adv320B0Span5p22_0_2,cap_adv320B0Span5p22_0_3,cap_adv320B0Span5p22_0_4,cap_adv320B0Span5p22_0_5,cap_adv320B0Span5p22_0_6,cap_adv320B0Span5p22_0_7,cap_adv320B0Span5p22_0_8]
  extra := asRow 0 0

private def leaf_adv320B0Span5p22_0_0 : ReplayLeaf 117 9 := (decodeReplayLeaf 16 720225158891896959031606458729428627086900086220556650635264359050192951392053579419488410973127498633250602850140789176383232314668622706700025517797065294191435736360099946462318573175827356315111770270691286958799506297706244320675346434949376 (-3852877594103799/976562500000000:ℚ) true)
private def leaf_adv320B0Span5p22_0_1 : ReplayLeaf 117 9 := (decodeReplayLeaf 16 3349865422483503697739857331292284956436441776823326024393646139037002304574326066523404078149826551416016667338680185828019292889730484030370429581751159204995078090905542459505439377744891146654080151499740802197263120137932614153052665032880258 (-120570783471952328157/31250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p22_0_2 : ReplayLeaf 117 9 := (decodeReplayLeaf 16 3325589213594035636562433520258872624190601359777682859125022696769752560994332722975395229378476051486574758605971871745885034077034074698743198388006453414309623208105447731013717733660712643772817555204307214531139215681300735104339903897768195 (-1915152261419054282673/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p22_0_3 : ReplayLeaf 117 9 := (decodeReplayLeaf 16 2581462401404473340917467116723668602123374129839251922819326730908753464935177145216988116636315193804966396331573634679349330999843706968391586920048688363890914271223685713757157639212051199632007330250888962082098380039080847408059756635955333 (-97887026082513187749/25000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p22_0_4 : ReplayLeaf 117 9 := (decodeReplayLeaf 16 2532037958409918449550951618854309780128495650594090630101025326852767158525081686919023901545890326698839462657410009530648304100172965691933784149196754912370465986576252705043099881140962324629390511618150481816238729085320322589987828567392517 (-794984890780948473/200000000000000000:ℚ) true)
private def leaf_adv320B0Span5p22_0_5 : ReplayLeaf 117 9 := (decodeReplayLeaf 16 1722958017629672822985168206133464685164227520973784064917643356534442535439977814730305315926730477613677720987670709518080790813099252543693450954693402841705908855933827158753885195374504985081892396038868333903040308788801717873319364453658757 (-971900225607389159979/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p22_0_6 : ReplayLeaf 117 9 := (decodeReplayLeaf 16 1041627856488109069944162755372443639207659697741166196284693975603280148163160288100489015745321562735175011063589006463532502093899813348219206326806126133953415832067092645288001970382072758753463552070956205943626301936882993747793846356119682 (-49109716760603998263/12500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p22_0_7 : ReplayLeaf 117 9 := (decodeReplayLeaf 16 2788902715501619579752755949585746339033466594951202368612034416613887912116496584791907767655706320352201946381315457018782804300515295280365932752259448136819430102753953013228291443215390492811579920220341235276152142800808577088838608235196546 (-962553148911666960183/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p22_0_8 : ReplayLeaf 117 9 := (decodeReplayLeaf 16 3248154890378502666324207443278895772051732520264713415379191641121096096905237738924102732640449762203209505428614493696367794663585383309831464190142578707652084878671881915075689796407294115658509047794016311502076366373321294165234321000816770 (-935279551887059049207/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p22_0_9 : ReplayLeaf 117 9 := (decodeReplayLeaf 16 1967946103326885454716528506207686451768367157739421580498952336243375260401791927207983077443288826558100008650950865602001256046512752642316604466397625816698889345768429116072133403825247455908132346136242467786007594337796758470922375746211970 (-49364039519524833657/12500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p22_0_10 : ReplayLeaf 117 9 := (decodeReplayLeaf 16 3240826403906659464536390788778770693534199259556623503223691416600505809684190586022879142046187711790307683508152199844308774753786710515585778516308420407937601303070182206482359690103924494525220480091559722418502412296608259435553084230791303 (-983593003233142745811/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p22_0_11 : ReplayLeaf 117 9 := (decodeReplayLeaf 16 2352281807656863003221513093373894097927768354645215121686901294594365942208985802194508547629700783692981092164777373502338749945247428136209688911901023202961983784726684150645511133147082017702372479883223549296667306570209337460674940957212933 (-486586971215169782493/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p22_0_12 : ReplayLeaf 117 9 := (decodeReplayLeaf 16 2768447435163780266184291668092924460856672498499376449969066306176149632662445712933719828842938618799359870045574340717472980044809481586288378754593478913510497435570584327969743618104352168315117029515494145790716852698355787262236434962374786 (-9904055279577221823/2500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p22_0_13 : ReplayLeaf 117 9 := (decodeReplayLeaf 16 3368155108852677893246728006686183666686487557505579090669438728899445644004779364992884488061964026430586222888268854956209953026751550706293391788180797794133636434654696992262307258888693849910206297254868446877817947559601817072534391364452870 (-7758661044423609/2000000000000000:ℚ) true)
private def leaf_adv320B0Span5p22_0_14 : ReplayLeaf 117 9 := (decodeReplayLeaf 16 3364061442882585852115150939026595382647675372730047833963102345447268574627661011981256119847011134378970858252070464700856285799823741935285783535946052801189174582494621590355848485960033742196452398629245025695585633410237117202445880026399238 (-1937307778989324723219/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p22_0_15 : ReplayLeaf 117 9 := (decodeReplayLeaf 16 3009124493248548349186688511249375097205560701054857967674258867494805857271918692028259129071370183396909072113178494693962910133702898063624011466429092675500665343404315075524747949906834021888993159603543470434280335495493979424497344562061831 (-992207073629402632299/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p22_0_16 : ReplayLeaf 117 9 := (decodeReplayLeaf 16 2254483654879559433598184498232917600081846937975052202625694292167648231796765030913194425271988894737907895202103657471465008879072598299971553762981702041256142568340163725460190246033025515226200773772702230017344329100874849627807666561953922 (-99362869279183158501/25000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p22_0_17 : ReplayLeaf 117 9 := (decodeReplayLeaf 16 3332772175860267550289314642567928807456468276947968938020093402230319317626515416695635296789830850223263071716954467925790376659017669827842541562960785771956109993387411825004226559567696832648684403109192055939071802039175560496710607619375232 (-19192888030739997/5000000000000000:ℚ) true)
private def leaf_adv320B0Span5p22_0_18 : ReplayLeaf 117 9 := (decodeReplayLeaf 16 3284297898875466414167924354321158335752677993338768976518313785684486410490674462343137369265834737613482716685417288341948401552250832356559397962211277798776768551191171073091122577188757358826117595738942100893559862175220740595035383108481154 (-1891373257563302324469/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p22_0_19 : ReplayLeaf 117 9 := (decodeReplayLeaf 16 2278216785249786958481216145990668471795355048289470749634081826991228003869023927325703648532849050375297779778588549056284945624824763171720220417329040456536669606359766501560110233201150391539017735364039920149059839176706246786678529103589506 (-3140784679237124571/800000000000000000:ℚ) true)
private def leaf_adv320B0Span5p22_0_20 : ReplayLeaf 117 9 := (decodeReplayLeaf 16 1848000661549399538131368900826279012083963191347893156674900406397214563956474377706636298735953499329712353523291162380081491355198098218693652339134942641561729368482594497161404098369988262529617961220440941437115994934595859694476579418796162 (-248623796048652206097/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p22_0_21 : ReplayLeaf 117 9 := (decodeReplayLeaf 16 2230089062686976073923703147319874355747637557956971723407318753834673187488061240633560779655803591975064879136089226547325471176146153674285631339423690412681107721621235933297892121317139493332573276020763778334167526201244796642436026753933442 (-99439450011194607/25000000000000000:ℚ) true)
private def leaf_adv320B0Span5p22_0_22 : ReplayLeaf 117 9 := (decodeReplayLeaf 16 2549655399527145914860941461210562751341551516230662893749734595500075754295731555967936308510380085449953110970720018190659995784008593919095008664852150012725136950955314453945438845286992681355228685802585124038631095565040683508760166868746370 (-1986600956892071953263/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p22_0_23 : ReplayLeaf 117 9 := (decodeReplayLeaf 16 2545690014694092499199982039944525777509780146748069635503090922538314331210608487227496866517164626392769533048984139841560635756220557966080223240480821197293843987124820284088804459337817390679587229801237855819580408655591214775540959085121666 (-247385144883653883/62500000000000000:ℚ) true)
private def leaf_adv320B0Span5p22_0_24 : ReplayLeaf 117 9 := (decodeReplayLeaf 16 2151818632974195321712269138232974791114687855592921152950118520204830490893395170971054923308363015615989720237372179974961482088874273404828397688205243206116056979372441440612513256966570010954721755464705577369215195166231023031618870224875650 (-7940823172358186127/2000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p22_0_25 : ReplayLeaf 117 9 := (decodeReplayLeaf 16 1418988974002881784773800574692767223768902791930805076727705202495660757600049634205519851002396351037110593690247630006579282389150632906573947552739302160855022932635410822015479474854495799981103103019760858466509424931246135049833707807596674 (-62114303873545366221/15625000000000000000:ℚ) true)

private def tree_adv320B0Span5p22_0 : ChartTree 117 9 :=
  .split 1 false
    (.split 2 false
      (.split 1 true
        (.split 0 true
          (.split 0 false
            (.leaf leaf_adv320B0Span5p22_0_0)
            (.leaf leaf_adv320B0Span5p22_0_1))
          (.leaf leaf_adv320B0Span5p22_0_2))
        (.leaf leaf_adv320B0Span5p22_0_3))
      (.split 2 true
        (.split 1 true
          (.leaf leaf_adv320B0Span5p22_0_4)
          (.leaf leaf_adv320B0Span5p22_0_5))
        (.split 1 true
          (.split 0 true
            (.split 0 false
              (.leaf leaf_adv320B0Span5p22_0_6)
              (.leaf leaf_adv320B0Span5p22_0_7))
            (.leaf leaf_adv320B0Span5p22_0_8))
          (.leaf leaf_adv320B0Span5p22_0_9))))
    (.split 1 true
      (.split 2 false
        (.leaf leaf_adv320B0Span5p22_0_10)
        (.split 2 true
          (.leaf leaf_adv320B0Span5p22_0_11)
          (.leaf leaf_adv320B0Span5p22_0_12)))
      (.split 2 false
        (.split 2 true
          (.leaf leaf_adv320B0Span5p22_0_13)
          (.leaf leaf_adv320B0Span5p22_0_14))
        (.split 2 true
          (.split 1 false
            (.leaf leaf_adv320B0Span5p22_0_15)
            (.split 0 true
              (.split 0 false
                (.leaf leaf_adv320B0Span5p22_0_16)
                (.leaf leaf_adv320B0Span5p22_0_17))
              (.leaf leaf_adv320B0Span5p22_0_18)))
          (.split 0 true
            (.split 0 false
              (.split 1 false
                (.split 2 false
                  (.leaf leaf_adv320B0Span5p22_0_19)
                  (.leaf leaf_adv320B0Span5p22_0_20))
                (.leaf leaf_adv320B0Span5p22_0_21))
              (.split 2 false
                (.leaf leaf_adv320B0Span5p22_0_22)
                (.split 1 false
                  (.leaf leaf_adv320B0Span5p22_0_23)
                  (.leaf leaf_adv320B0Span5p22_0_24))))
            (.leaf leaf_adv320B0Span5p22_0_25)))))

private theorem support_adv320B0Span5p22_0 : ∀ j, ((model_adv320B0Span5p22_0.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p22_0_0_valid : leaf_adv320B0Span5p22_0_0.Valid model_adv320B0Span5p22_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false) leaf_adv320B0Span5p22_0_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p22_0_1_valid : leaf_adv320B0Span5p22_0_1.Valid model_adv320B0Span5p22_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false true) leaf_adv320B0Span5p22_0_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p22_0_2_valid : leaf_adv320B0Span5p22_0_2.Valid model_adv320B0Span5p22_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_adv320B0Span5p22_0_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p22_0_3_valid : leaf_adv320B0Span5p22_0_3.Valid model_adv320B0Span5p22_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_adv320B0Span5p22_0_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p22_0_4_valid : leaf_adv320B0Span5p22_0_4.Valid model_adv320B0Span5p22_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 1 true false) leaf_adv320B0Span5p22_0_4 (by decide +kernel)
private theorem leaf_adv320B0Span5p22_0_5_valid : leaf_adv320B0Span5p22_0_5.Valid model_adv320B0Span5p22_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 1 true true) leaf_adv320B0Span5p22_0_5 (by decide +kernel)
private theorem leaf_adv320B0Span5p22_0_6_valid : leaf_adv320B0Span5p22_0_6.Valid model_adv320B0Span5p22_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false false) leaf_adv320B0Span5p22_0_6 (by decide +kernel)
private theorem leaf_adv320B0Span5p22_0_7_valid : leaf_adv320B0Span5p22_0_7.Valid model_adv320B0Span5p22_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false true) leaf_adv320B0Span5p22_0_7 (by decide +kernel)
private theorem leaf_adv320B0Span5p22_0_8_valid : leaf_adv320B0Span5p22_0_8.Valid model_adv320B0Span5p22_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true true) leaf_adv320B0Span5p22_0_8 (by decide +kernel)
private theorem leaf_adv320B0Span5p22_0_9_valid : leaf_adv320B0Span5p22_0_9.Valid model_adv320B0Span5p22_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) leaf_adv320B0Span5p22_0_9 (by decide +kernel)
private theorem leaf_adv320B0Span5p22_0_10_valid : leaf_adv320B0Span5p22_0_10.Valid model_adv320B0Span5p22_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false).bisect 2 false false) leaf_adv320B0Span5p22_0_10 (by decide +kernel)
private theorem leaf_adv320B0Span5p22_0_11_valid : leaf_adv320B0Span5p22_0_11.Valid model_adv320B0Span5p22_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 2 true false) leaf_adv320B0Span5p22_0_11 (by decide +kernel)
private theorem leaf_adv320B0Span5p22_0_12_valid : leaf_adv320B0Span5p22_0_12.Valid model_adv320B0Span5p22_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 2 true true) leaf_adv320B0Span5p22_0_12 (by decide +kernel)
private theorem leaf_adv320B0Span5p22_0_13_valid : leaf_adv320B0Span5p22_0_13.Valid model_adv320B0Span5p22_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 2 true false) leaf_adv320B0Span5p22_0_13 (by decide +kernel)
private theorem leaf_adv320B0Span5p22_0_14_valid : leaf_adv320B0Span5p22_0_14.Valid model_adv320B0Span5p22_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 2 true true) leaf_adv320B0Span5p22_0_14 (by decide +kernel)
private theorem leaf_adv320B0Span5p22_0_15_valid : leaf_adv320B0Span5p22_0_15.Valid model_adv320B0Span5p22_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 1 false false) leaf_adv320B0Span5p22_0_15 (by decide +kernel)
private theorem leaf_adv320B0Span5p22_0_16_valid : leaf_adv320B0Span5p22_0_16.Valid model_adv320B0Span5p22_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 0 false false) leaf_adv320B0Span5p22_0_16 (by decide +kernel)
private theorem leaf_adv320B0Span5p22_0_17_valid : leaf_adv320B0Span5p22_0_17.Valid model_adv320B0Span5p22_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 0 false true) leaf_adv320B0Span5p22_0_17 (by decide +kernel)
private theorem leaf_adv320B0Span5p22_0_18_valid : leaf_adv320B0Span5p22_0_18.Valid model_adv320B0Span5p22_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 0 true true) leaf_adv320B0Span5p22_0_18 (by decide +kernel)
private theorem leaf_adv320B0Span5p22_0_19_valid : leaf_adv320B0Span5p22_0_19.Valid model_adv320B0Span5p22_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false) leaf_adv320B0Span5p22_0_19 (by decide +kernel)
private theorem leaf_adv320B0Span5p22_0_20_valid : leaf_adv320B0Span5p22_0_20.Valid model_adv320B0Span5p22_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_adv320B0Span5p22_0_20 (by decide +kernel)
private theorem leaf_adv320B0Span5p22_0_21_valid : leaf_adv320B0Span5p22_0_21.Valid model_adv320B0Span5p22_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_adv320B0Span5p22_0_21 (by decide +kernel)
private theorem leaf_adv320B0Span5p22_0_22_valid : leaf_adv320B0Span5p22_0_22.Valid model_adv320B0Span5p22_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 2 false false) leaf_adv320B0Span5p22_0_22 (by decide +kernel)
private theorem leaf_adv320B0Span5p22_0_23_valid : leaf_adv320B0Span5p22_0_23.Valid model_adv320B0Span5p22_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false) leaf_adv320B0Span5p22_0_23 (by decide +kernel)
private theorem leaf_adv320B0Span5p22_0_24_valid : leaf_adv320B0Span5p22_0_24.Valid model_adv320B0Span5p22_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true) leaf_adv320B0Span5p22_0_24 (by decide +kernel)
private theorem leaf_adv320B0Span5p22_0_25_valid : leaf_adv320B0Span5p22_0_25.Valid model_adv320B0Span5p22_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 0 true true) leaf_adv320B0Span5p22_0_25 (by decide +kernel)

private theorem valid_adv320B0Span5p22_0 : tree_adv320B0Span5p22_0.Valid model_adv320B0Span5p22_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv320B0Span5p22_0_0_valid,leaf_adv320B0Span5p22_0_1_valid⟩,leaf_adv320B0Span5p22_0_2_valid⟩,leaf_adv320B0Span5p22_0_3_valid⟩,⟨⟨leaf_adv320B0Span5p22_0_4_valid,leaf_adv320B0Span5p22_0_5_valid⟩,⟨⟨⟨leaf_adv320B0Span5p22_0_6_valid,leaf_adv320B0Span5p22_0_7_valid⟩,leaf_adv320B0Span5p22_0_8_valid⟩,leaf_adv320B0Span5p22_0_9_valid⟩⟩⟩,⟨⟨leaf_adv320B0Span5p22_0_10_valid,⟨leaf_adv320B0Span5p22_0_11_valid,leaf_adv320B0Span5p22_0_12_valid⟩⟩,⟨⟨leaf_adv320B0Span5p22_0_13_valid,leaf_adv320B0Span5p22_0_14_valid⟩,⟨⟨leaf_adv320B0Span5p22_0_15_valid,⟨⟨leaf_adv320B0Span5p22_0_16_valid,leaf_adv320B0Span5p22_0_17_valid⟩,leaf_adv320B0Span5p22_0_18_valid⟩⟩,⟨⟨⟨⟨leaf_adv320B0Span5p22_0_19_valid,leaf_adv320B0Span5p22_0_20_valid⟩,leaf_adv320B0Span5p22_0_21_valid⟩,⟨leaf_adv320B0Span5p22_0_22_valid,⟨leaf_adv320B0Span5p22_0_23_valid,leaf_adv320B0Span5p22_0_24_valid⟩⟩⟩,leaf_adv320B0Span5p22_0_25_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B0Span5p22_0 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p22_0.orders model_adv320B0Span5p22_0.signs := by
    simpa only [model_adv320B0Span5p22_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p22_0.orders model_adv320B0Span5p22_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p22_0.orders model_adv320B0Span5p22_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p22_0.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p22_0_0_valid
    · exact cap_adv320B0Span5p22_0_1_valid
    · exact cap_adv320B0Span5p22_0_2_valid
    · exact cap_adv320B0Span5p22_0_3_valid
    · exact cap_adv320B0Span5p22_0_4_valid
    · exact cap_adv320B0Span5p22_0_5_valid
    · exact cap_adv320B0Span5p22_0_6_valid
    · exact cap_adv320B0Span5p22_0_7_valid
    · exact cap_adv320B0Span5p22_0_8_valid
  have hExtra : model_adv320B0Span5p22_0.extra.eval (chartPoint p X)≤model_adv320B0Span5p22_0.extra.bound := by
    simp only [model_adv320B0Span5p22_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p22_0.signs i (model_adv320B0Span5p22_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p22_0 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p22_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p22_0 valid_adv320B0Span5p22_0
private def model_adv320B0Span5p22_1 : ChartReplay 64 21 4 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 2859353269901427848120682848675134992741637896191055499393885524246276405580393965804112301722723801626371844926613479887318917166631444408266564793881115705375386774401393762521934271635634680104656879810308365028691456329580360219563671156579060129771134789825276882389033463621014660119480240577648937208855272445305535584960760730409204240350770323375162096088516193650070850740020146726342860924061359839211314875480189790702993275673884097907018173440636843766700190879365618883133263109634918015290763741234010364067742673201156908518228 j.val
  caps := ![cap_adv320B0Span5p22_0_0,cap_adv320B0Span5p22_0_2,cap_adv320B0Span5p22_0_4,cap_adv320B0Span5p22_0_6]
  extra := asRow 0 0

private def leaf_adv320B0Span5p22_1_0 : ReplayLeaf 21 4 := (decodeReplayLeaf 16 3402006925077869337765497961753763379041836680464652343618436846595154599318791944506144097293121361875268851302482446438922399403042918750951074569269151244079633020007320990895431796533725665501560064105802613869960169000605946465821317463175680 (-1987344895596241871613/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p22_1_1 : ReplayLeaf 21 4 := (decodeReplayLeaf 16 2479218844895743051401971964376263039719794422856540267436001036756878954714544560631817171473795904228181436142298349021138163002032736022942967606161671719781471415899602884113924839458719986641989036332998000697431044940830393627065854918496386 (-59974144016421409869/15625000000000000000:ℚ) true)
private def leaf_adv320B0Span5p22_1_2 : ReplayLeaf 21 4 := (decodeReplayLeaf 16 2155522011724512378214878472989522685001375829368979068501980050094104195151574947275735311575366539665824993418766756520695856901849389711145902209545689685928381818388597861062213442400428146136867233702768881230421516314764979706523027351658630 (-1917189229441186651041/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p22_1_3 : ReplayLeaf 21 4 := (decodeReplayLeaf 16 2425005569379537470233602347322198587123660842465244475403658253382240913216714284232681323776487716663626542031770119919609564057444051680720485391088596184439455176625835667695092818247026997207235003010204112995792263985015628801414856558862851 (-1971668622616757542293/500000000000000000000:ℚ) true)

private def tree_adv320B0Span5p22_1 : ChartTree 21 4 :=
  .split 1 true
    (.split 1 false
      (.leaf leaf_adv320B0Span5p22_1_0)
      (.leaf leaf_adv320B0Span5p22_1_1))
    (.split 1 false
      (.leaf leaf_adv320B0Span5p22_1_2)
      (.leaf leaf_adv320B0Span5p22_1_3))

private theorem support_adv320B0Span5p22_1 : ∀ j, ((model_adv320B0Span5p22_1.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p22_1_0_valid : leaf_adv320B0Span5p22_1_0.Valid model_adv320B0Span5p22_1 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) leaf_adv320B0Span5p22_1_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p22_1_1_valid : leaf_adv320B0Span5p22_1_1.Valid model_adv320B0Span5p22_1 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv320B0Span5p22_1_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p22_1_2_valid : leaf_adv320B0Span5p22_1_2.Valid model_adv320B0Span5p22_1 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false) leaf_adv320B0Span5p22_1_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p22_1_3_valid : leaf_adv320B0Span5p22_1_3.Valid model_adv320B0Span5p22_1 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true) leaf_adv320B0Span5p22_1_3 (by decide +kernel)

private theorem valid_adv320B0Span5p22_1 : tree_adv320B0Span5p22_1.Valid model_adv320B0Span5p22_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv320B0Span5p22_1_0_valid,leaf_adv320B0Span5p22_1_1_valid⟩,⟨leaf_adv320B0Span5p22_1_2_valid,leaf_adv320B0Span5p22_1_3_valid⟩⟩

theorem middlePrimal_replay_adv320B0Span5p22_1 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p22_1.orders model_adv320B0Span5p22_1.signs := by
    simpa only [model_adv320B0Span5p22_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p22_1.orders model_adv320B0Span5p22_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p22_1.orders model_adv320B0Span5p22_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p22_1.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p22_0_0_valid
    · exact cap_adv320B0Span5p22_0_2_valid
    · exact cap_adv320B0Span5p22_0_4_valid
    · exact cap_adv320B0Span5p22_0_6_valid
  have hExtra : model_adv320B0Span5p22_1.extra.eval (chartPoint p X)≤model_adv320B0Span5p22_1.extra.bound := by
    simp only [model_adv320B0Span5p22_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p22_1.signs i (model_adv320B0Span5p22_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p22_1 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p22_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p22_1 valid_adv320B0Span5p22_1
private def model_adv320B0Span5p22_2 : ChartReplay 64 47 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 21598172118688628040098438753242222427430184345778200821360915501693502184825972124966438894404571097112570926034193146598637631980708603502149853002883871482915834890531754235497139282198813402401367700775737162298415703219041509712659361496219591812508361640793395418973364774813979459579341679582111251276350242115243711848507030327759412736909131207161000006669513668144926976642075467209324393600160056169724278254453036811833821747168874022506291489734632185238269696322541870310337171002937463134633272899921274038125948962771620511883068085114189514470043046576209030775137800490772938745113501373355093138629011564759656728840304534989253398531865564197868515343321893784202098417794656790356296681957102404017040032611957628231056250267280658786591638821650623892127747918886660542365968414728939462418163418246804863615253404553371666390225818669146947828104795226423279920034878919140250497453362340796760358539379474358900103812897565200469602515786946489837803803566936575959929161519112787827415023206344546830351684162798514538662985039804257726662993053212001447462236152651284067529881764011843136329668221148219036441993140879316035814297398305333157117083523745013268775685935576152161596940957582 j.val
  caps := ![cap_adv320B0Span5p22_0_0,cap_adv320B0Span5p22_0_2,cap_adv320B0Span5p22_0_3,cap_adv320B0Span5p22_0_4,cap_adv320B0Span5p22_0_6,cap_adv320B0Span5p22_0_1]
  extra := asRow 0 0

private def leaf_adv320B0Span5p22_2_0 : ReplayLeaf 47 6 := (decodeReplayLeaf 16 382217568588863072483534119080270913794659555935149710117980245259745120086074479181759121526315449617897014194188732165356735220114691231974876019072745041134587935807796438491487946050604215810636955107609883107630806160338554411298458806731008 (-988357400617231503/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p22_2_1 : ReplayLeaf 47 6 := (decodeReplayLeaf 16 2277115442850312369055472472223002472113034227878807280873678972398116558233290773131661805272223327711641562060743725686755809554652597356421817793104285273817897553034808110925972784016594345696939988394225038304477381654845040488367982471082240 (-1970099697351037595319/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p22_2_2 : ReplayLeaf 47 6 := (decodeReplayLeaf 16 2012426864792744514061572511239398053453060469484024684669880513948420996104455164828152673857882608358928161463375778604948608424400964219288385727884656264692552873023514389448294692013140901105515984058837199386368979293371039303144740649582848 (-77513496547026128103/20000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p22_2_3 : ReplayLeaf 47 6 := (decodeReplayLeaf 16 1975586579942779121457191153839044510863820385759421363337728034096181292642517128318611852526145427207161258333125713370335488076930491478964445360854404922555164823626841252499882881232149274143426921209444669192767030434549659486675798882488450 (-245425513720519468647/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p22_2_4 : ReplayLeaf 47 6 := (decodeReplayLeaf 16 1996103513367192028508241854899908470913840114295930003649157322278947560924802971681322468488720105219676522794603908908308042949452670521090919372974912649133225946240109370204570244103432704968584223702417293436795902257903509460430821639229568 (-122723542030254908559/31250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p22_2_5 : ReplayLeaf 47 6 := (decodeReplayLeaf 16 2211695865812504932695916821371072214008835242433370119965029279484313840615828425371852463440847770226623406408136170966553990855092144370708323064488149695282024443881411494197171768523825831044595353916684471368628171266064141753404019555631364 (-15326953395285007071/3906250000000000000:ℚ) true)
private def leaf_adv320B0Span5p22_2_6 : ReplayLeaf 47 6 := (decodeReplayLeaf 16 2274516922835205527562631726775199168125453457043441268676740297325133002560660967863118078843469636554597152784230274537574832724758762606052709854658381649590094655552376867788925661503574929465321852406499455668285853907739735625053314612220164 (-489929642494243919523/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p22_2_7 : ReplayLeaf 47 6 := (decodeReplayLeaf 16 1092348707351230994344335189525915892428785567678264415801914733424680273238007931974679191065704092665450124605961036474785701694898582067656505230750090958021614655165605199003499616689228583508815901105846886761593258632305324728412675877105924 (-497136888282752526129/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p22_2_8 : ReplayLeaf 47 6 := (decodeReplayLeaf 16 3161714397841040907890287294646657128524426438404585246768437715592761870283007990353850939236844233163344055778084002731560027942241405667695995458248023866634737366408260218626930821199588859521022771509363311783123916090253115367730161644142852 (-9103897216351992123/2500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p22_2_9 : ReplayLeaf 47 6 := (decodeReplayLeaf 16 2984695024214849273893319334231376359820871435855702565173501660727087713211983254425083407087356879767032617462361941597207826793692272847222975146862050403956681777882981756826053814322667261049202653888236318788843729935519249954016734411948292 (-859418452796749317009/250000000000000000000:ℚ) true)

private def tree_adv320B0Span5p22_2 : ChartTree 47 6 :=
  .split 0 false
    (.split 0 true
      (.split 1 true
        (.split 1 false
          (.leaf leaf_adv320B0Span5p22_2_0)
          (.leaf leaf_adv320B0Span5p22_2_1))
        (.leaf leaf_adv320B0Span5p22_2_2))
      (.leaf leaf_adv320B0Span5p22_2_3))
    (.split 0 true
      (.leaf leaf_adv320B0Span5p22_2_4)
      (.split 2 false
        (.leaf leaf_adv320B0Span5p22_2_5)
        (.split 2 true
          (.leaf leaf_adv320B0Span5p22_2_6)
          (.split 1 true
            (.split 1 false
              (.leaf leaf_adv320B0Span5p22_2_7)
              (.leaf leaf_adv320B0Span5p22_2_8))
            (.leaf leaf_adv320B0Span5p22_2_9)))))

private theorem support_adv320B0Span5p22_2 : ∀ j, ((model_adv320B0Span5p22_2.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p22_2_0_valid : leaf_adv320B0Span5p22_2_0.Valid model_adv320B0Span5p22_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false) leaf_adv320B0Span5p22_2_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p22_2_1_valid : leaf_adv320B0Span5p22_2_1.Valid model_adv320B0Span5p22_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 1 false true) leaf_adv320B0Span5p22_2_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p22_2_2_valid : leaf_adv320B0Span5p22_2_2.Valid model_adv320B0Span5p22_2 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 0 true false).bisect 1 true true) leaf_adv320B0Span5p22_2_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p22_2_3_valid : leaf_adv320B0Span5p22_2_3.Valid model_adv320B0Span5p22_2 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_2) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 0 true true) leaf_adv320B0Span5p22_2_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p22_2_4_valid : leaf_adv320B0Span5p22_2_4.Valid model_adv320B0Span5p22_2 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_2) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true false) leaf_adv320B0Span5p22_2_4 (by decide +kernel)
private theorem leaf_adv320B0Span5p22_2_5_valid : leaf_adv320B0Span5p22_2_5.Valid model_adv320B0Span5p22_2 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true).bisect 2 false false) leaf_adv320B0Span5p22_2_5 (by decide +kernel)
private theorem leaf_adv320B0Span5p22_2_6_valid : leaf_adv320B0Span5p22_2_6.Valid model_adv320B0Span5p22_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 2 true false) leaf_adv320B0Span5p22_2_6 (by decide +kernel)
private theorem leaf_adv320B0Span5p22_2_7_valid : leaf_adv320B0Span5p22_2_7.Valid model_adv320B0Span5p22_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 1 false false) leaf_adv320B0Span5p22_2_7 (by decide +kernel)
private theorem leaf_adv320B0Span5p22_2_8_valid : leaf_adv320B0Span5p22_2_8.Valid model_adv320B0Span5p22_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 1 false true) leaf_adv320B0Span5p22_2_8 (by decide +kernel)
private theorem leaf_adv320B0Span5p22_2_9_valid : leaf_adv320B0Span5p22_2_9.Valid model_adv320B0Span5p22_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 2 true true).bisect 1 true true) leaf_adv320B0Span5p22_2_9 (by decide +kernel)

private theorem valid_adv320B0Span5p22_2 : tree_adv320B0Span5p22_2.Valid model_adv320B0Span5p22_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B0Span5p22_2_0_valid,leaf_adv320B0Span5p22_2_1_valid⟩,leaf_adv320B0Span5p22_2_2_valid⟩,leaf_adv320B0Span5p22_2_3_valid⟩,⟨leaf_adv320B0Span5p22_2_4_valid,⟨leaf_adv320B0Span5p22_2_5_valid,⟨leaf_adv320B0Span5p22_2_6_valid,⟨⟨leaf_adv320B0Span5p22_2_7_valid,leaf_adv320B0Span5p22_2_8_valid⟩,leaf_adv320B0Span5p22_2_9_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B0Span5p22_2 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p22_2.orders model_adv320B0Span5p22_2.signs := by
    simpa only [model_adv320B0Span5p22_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p22_2.orders model_adv320B0Span5p22_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p22_2.orders model_adv320B0Span5p22_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p22_2.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p22_0_0_valid
    · exact cap_adv320B0Span5p22_0_2_valid
    · exact cap_adv320B0Span5p22_0_3_valid
    · exact cap_adv320B0Span5p22_0_4_valid
    · exact cap_adv320B0Span5p22_0_6_valid
    · exact cap_adv320B0Span5p22_0_1_valid
  have hExtra : model_adv320B0Span5p22_2.extra.eval (chartPoint p X)≤model_adv320B0Span5p22_2.extra.bound := by
    simp only [model_adv320B0Span5p22_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p22_2.signs i (model_adv320B0Span5p22_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p22_2 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p22_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p22_2 valid_adv320B0Span5p22_2
private def cap_adv320B0Span5p22_3_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(10452569/25000000:ℚ),(4595667/20000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p22_3_3_valid : cap_adv320B0Span5p22_3_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p22_3_3) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p22_3 : ChartReplay 64 10 4 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 881132359866124542447951748495977331634106304797593314187200110458230214576328842084801279045536771144175725042899625100945572079510270841350147584085751057982373154791306516505726772628694659829173646123722964419336802021271195107620841097878123095018070288 j.val
  caps := ![cap_adv320B0Span5p22_0_0,cap_adv320B0Span5p22_0_4,cap_adv320B0Span5p22_0_5,cap_adv320B0Span5p22_3_3]
  extra := asRow 0 0

private def leaf_adv320B0Span5p22_3_0 : ReplayLeaf 10 4 := (decodeReplayLeaf 16 3120894506533491099287814872313934936618103000184552870689612347334140568308792548899130968006097708547328612888906299449817046244600215142415670993495322166196811384313220684353214709953566005392658036452108963556698734614141025840186071827374336 (-248312251294583524143/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p22_3_1 : ReplayLeaf 10 4 := (decodeReplayLeaf 16 2538141327464376147112192856433078031850514375767447859029903291458975488972211021224142233966267265565302466268669793933669965641836738094286912927893551651452890638985132402455102676054155687455476021029403897910450767832410056092382351303209090 (-464360441635423173/125000000000000000:ℚ) true)
private def leaf_adv320B0Span5p22_3_2 : ReplayLeaf 10 4 := (decodeReplayLeaf 16 2324269479024334705557738379546429962633608838413165196213810135754130176847747237838457290149776293929774471561678048448902163631922639662996841323719719167900686764799974887844419664173440964768433825172105339821000890824398666058039536644849792 (-3032523401156814969/781250000000000000:ℚ) true)

private def tree_adv320B0Span5p22_3 : ChartTree 10 4 :=
  .split 0 false
    (.split 0 true
      (.leaf leaf_adv320B0Span5p22_3_0)
      (.leaf leaf_adv320B0Span5p22_3_1))
    (.leaf leaf_adv320B0Span5p22_3_2)

private theorem support_adv320B0Span5p22_3 : ∀ j, ((model_adv320B0Span5p22_3.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p22_3_0_valid : leaf_adv320B0Span5p22_3_0.Valid model_adv320B0Span5p22_3 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_3) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 0 true false) leaf_adv320B0Span5p22_3_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p22_3_1_valid : leaf_adv320B0Span5p22_3_1.Valid model_adv320B0Span5p22_3 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_3) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 0 true true) leaf_adv320B0Span5p22_3_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p22_3_2_valid : leaf_adv320B0Span5p22_3_2.Valid model_adv320B0Span5p22_3 ((tailRatioRanges (1:ℚ)).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_3) (R:=(tailRatioRanges (1:ℚ)).bisect 0 false true) leaf_adv320B0Span5p22_3_2 (by decide +kernel)

private theorem valid_adv320B0Span5p22_3 : tree_adv320B0Span5p22_3.Valid model_adv320B0Span5p22_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv320B0Span5p22_3_0_valid,leaf_adv320B0Span5p22_3_1_valid⟩,leaf_adv320B0Span5p22_3_2_valid⟩

theorem middlePrimal_replay_adv320B0Span5p22_3 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p22_3.orders model_adv320B0Span5p22_3.signs := by
    simpa only [model_adv320B0Span5p22_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p22_3.orders model_adv320B0Span5p22_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p22_3.orders model_adv320B0Span5p22_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p22_3.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p22_0_0_valid
    · exact cap_adv320B0Span5p22_0_4_valid
    · exact cap_adv320B0Span5p22_0_5_valid
    · exact cap_adv320B0Span5p22_3_3_valid
  have hExtra : model_adv320B0Span5p22_3.extra.eval (chartPoint p X)≤model_adv320B0Span5p22_3.extra.bound := by
    simp only [model_adv320B0Span5p22_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p22_3.signs i (model_adv320B0Span5p22_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p22_3 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p22_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p22_3 valid_adv320B0Span5p22_3
private def cap_adv320B0Span5p22_4_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(24185781/100000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p22_4_1_valid : cap_adv320B0Span5p22_4_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p22_4_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p22_4_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(897194994383/1250000000000:ℚ),(9956093/25000000:ℚ),(14659007/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p22_4_5_valid : cap_adv320B0Span5p22_4_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p22_4_5) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(995717297069/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(995717297069/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p22_4_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(581670991047/1000000000000:ℚ),(35522297/100000000:ℚ),(50330731/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p22_4_7_valid : cap_adv320B0Span5p22_4_7.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p22_4_7) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(995717297069/2500000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(995717297069/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p22_4 : ChartReplay 64 41 11 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![true,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 102961084928190078130142437236216772804443372836453798185254332185121438694228745396393196543295023599107073818002870997039089546771808004492218722222904917580994808585786912029116235911664756235214763048153105267605409899608033424071591989406361405116054459324947607654808706495332992007290650126287226696369275906035014596928182220044906697156954001227009585853436993577223048274896937293522496638865477022114422278502144051579104309698137852343020933641784674988752636575854326353889330472165062601758918560759272704886757637147451235155016862526435969635771668234047025083896053210449464494686746574953902361779140948658201647874686701215408828443013743326079094965276390165158369540370116704599198412006118286625027659912372277767647921506029073744078337890088516378333369109075250209437566121279019283436599970220165702618557564327844507207093852052798440090271629011620364228579801474596461302301691503784431492759971289729096016337058692107731791126833647524816691595377135119941008980363440695884096925782147883311374442543021766560618443756240247476754 j.val
  caps := ![cap_adv320B0Span5p22_0_1,cap_adv320B0Span5p22_4_1,cap_adv320B0Span5p22_0_0,cap_adv320B0Span5p22_0_2,cap_adv320B0Span5p22_0_7,cap_adv320B0Span5p22_4_5,cap_adv320B0Span5p22_0_8,cap_adv320B0Span5p22_4_7,cap_adv320B0Span5p22_3_3,cap_adv320B0Span5p22_0_5,cap_adv320B0Span5p22_0_3]
  extra := asRow 0 0

private def leaf_adv320B0Span5p22_4_0 : ReplayLeaf 41 11 := (decodeReplayLeaf 16 1229436780733847351608408487994721359922378872983695530775420729152929032501689743855414895021107117146882939884873442396397340468873848709110232090277784758586547920627516423552486271508939359699714474682645452131835263815204869623226840525361285 (-30933519008139617517/7812500000000000000:ℚ) true)
private def leaf_adv320B0Span5p22_4_1 : ReplayLeaf 41 11 := (decodeReplayLeaf 16 868169879789290749302721503112645689172586029716295282551586174195707920699256415495074830704619816373141099622290332697275899484645617986172616124526304648666483890464125452439558156269089155488617711581029169284168336728606778284449266619973761 (-973958140431565603767/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p22_4_2 : ReplayLeaf 41 11 := (decodeReplayLeaf 16 757546660799079457706120767094240500735095689507409872213223778769852204403590480687210028360389080598573750837634459867607473268074248489014565742148880454557991668662654698847862680199781047788372733739215567262529630966598350275951533270159489 (-98315704270530710391/25000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p22_4_3 : ReplayLeaf 41 11 := (decodeReplayLeaf 16 297624584894074163721106446363218548871258044974335258599161524000972226937467862010982454960226806025390597859918495877836640163660032395421936975601010033074342208250238323019400846805104218173729119155771749282935732216176562622145535306207365 (-990960388426688195289/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p22_4_4 : ReplayLeaf 41 11 := (decodeReplayLeaf 16 537677897113122249146132176533856425055064103850611684493178005054442834204774877954700722259917973138663989575663071802862458334375085398259010708648024753373708759159663857566218847653730650264733541452913845001137865461820189172902753540001921 (-122253306711364769709/31250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p22_4_5 : ReplayLeaf 41 11 := (decodeReplayLeaf 16 712904330217879423391346554299583800152822911941364890583873430749090119904670001463429929591177066745750869755804652290564091083620306389431448716041905571624324030875024489973477641525585374505670038291744409555302537340084869703729571298816131 (-246837365226846616149/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p22_4_6 : ReplayLeaf 41 11 := (decodeReplayLeaf 16 785528462428031382096216248286093716951897424090514146349564127029890358825637041535025197202071429274430732617538929511537795706013798858828393695308408743445671765506874622279396526512602970859101471291282354805581245732677856230199581319393543 (-98852253197397062139/25000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p22_4_7 : ReplayLeaf 41 11 := (decodeReplayLeaf 16 1361329741559171475090090918512930163560196909283576086338889655282276300100342335493781675531726615316895768463313755178685412749003817526473276014165654182818845058651644611950987822747356513003601620708469209486663887641970824835884889568408072 (-248440222882158290241/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p22_4_8 : ReplayLeaf 41 11 := (decodeReplayLeaf 16 1668542123034273660808019991186596686563674163318600197210080174570953669415120798105599705680308214271598647898853606390756131971295867171542186084974479164126155805098450097237090931565875211054757654280741195383388104747220639083906942960443913 (-198781611276549505809/50000000000000000000:ℚ) true)

private def tree_adv320B0Span5p22_4 : ChartTree 41 11 :=
  .split 2 true
    (.split 1 false
      (.leaf leaf_adv320B0Span5p22_4_0)
      (.split 2 false
        (.split 0 false
          (.leaf leaf_adv320B0Span5p22_4_1)
          (.split 0 true
            (.leaf leaf_adv320B0Span5p22_4_2)
            (.split 1 true
              (.leaf leaf_adv320B0Span5p22_4_3)
              (.split 1 false
                (.leaf leaf_adv320B0Span5p22_4_4)
                (.split 0 true
                  (.leaf leaf_adv320B0Span5p22_4_5)
                  (.leaf leaf_adv320B0Span5p22_4_6))))))
        (.leaf leaf_adv320B0Span5p22_4_7)))
    (.leaf leaf_adv320B0Span5p22_4_8)

private theorem support_adv320B0Span5p22_4 : ∀ j, ((model_adv320B0Span5p22_4.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p22_4_0_valid : leaf_adv320B0Span5p22_4_0.Valid model_adv320B0Span5p22_4 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_4) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false) leaf_adv320B0Span5p22_4_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p22_4_1_valid : leaf_adv320B0Span5p22_4_1.Valid model_adv320B0Span5p22_4 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false) leaf_adv320B0Span5p22_4_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p22_4_2_valid : leaf_adv320B0Span5p22_4_2.Valid model_adv320B0Span5p22_4 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_4) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 0 true false) leaf_adv320B0Span5p22_4_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p22_4_3_valid : leaf_adv320B0Span5p22_4_3.Valid model_adv320B0Span5p22_4 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_4) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 1 true false) leaf_adv320B0Span5p22_4_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p22_4_4_valid : leaf_adv320B0Span5p22_4_4.Valid model_adv320B0Span5p22_4 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_4) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 1 false false) leaf_adv320B0Span5p22_4_4 (by decide +kernel)
private theorem leaf_adv320B0Span5p22_4_5_valid : leaf_adv320B0Span5p22_4_5.Valid model_adv320B0Span5p22_4 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_4) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 true false) leaf_adv320B0Span5p22_4_5 (by decide +kernel)
private theorem leaf_adv320B0Span5p22_4_6_valid : leaf_adv320B0Span5p22_4_6.Valid model_adv320B0Span5p22_4 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_4) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 true true) leaf_adv320B0Span5p22_4_6 (by decide +kernel)
private theorem leaf_adv320B0Span5p22_4_7_valid : leaf_adv320B0Span5p22_4_7.Valid model_adv320B0Span5p22_4 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_adv320B0Span5p22_4_7 (by decide +kernel)
private theorem leaf_adv320B0Span5p22_4_8_valid : leaf_adv320B0Span5p22_4_8.Valid model_adv320B0Span5p22_4 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p22_4) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv320B0Span5p22_4_8 (by decide +kernel)

private theorem valid_adv320B0Span5p22_4 : tree_adv320B0Span5p22_4.Valid model_adv320B0Span5p22_4 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv320B0Span5p22_4_0_valid,⟨⟨leaf_adv320B0Span5p22_4_1_valid,⟨leaf_adv320B0Span5p22_4_2_valid,⟨leaf_adv320B0Span5p22_4_3_valid,⟨leaf_adv320B0Span5p22_4_4_valid,⟨leaf_adv320B0Span5p22_4_5_valid,leaf_adv320B0Span5p22_4_6_valid⟩⟩⟩⟩⟩,leaf_adv320B0Span5p22_4_7_valid⟩⟩,leaf_adv320B0Span5p22_4_8_valid⟩

theorem middlePrimal_replay_adv320B0Span5p22_4 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![true,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p22_4.orders model_adv320B0Span5p22_4.signs := by
    simpa only [model_adv320B0Span5p22_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p22_4.orders model_adv320B0Span5p22_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p22_4.orders model_adv320B0Span5p22_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p22_4.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p22_0_1_valid
    · exact cap_adv320B0Span5p22_4_1_valid
    · exact cap_adv320B0Span5p22_0_0_valid
    · exact cap_adv320B0Span5p22_0_2_valid
    · exact cap_adv320B0Span5p22_0_7_valid
    · exact cap_adv320B0Span5p22_4_5_valid
    · exact cap_adv320B0Span5p22_0_8_valid
    · exact cap_adv320B0Span5p22_4_7_valid
    · exact cap_adv320B0Span5p22_3_3_valid
    · exact cap_adv320B0Span5p22_0_5_valid
    · exact cap_adv320B0Span5p22_0_3_valid
  have hExtra : model_adv320B0Span5p22_4.extra.eval (chartPoint p X)≤model_adv320B0Span5p22_4.extra.bound := by
    simp only [model_adv320B0Span5p22_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p22_4.signs i (model_adv320B0Span5p22_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p22_4 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p22_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p22_4 valid_adv320B0Span5p22_4
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (16/5 : ℝ)≤p) (hb : p≤(13/4 : ℝ))
    (i : Fin 5) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 5 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![0,1,2]]]
    let S : Fin 5 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,true],![true,false,true]],![![true,true,true],![true,false,true],![false,false,true]],![![true,true,true],![true,false,true],![true,false,false]],![![true,true,true],![true,false,true],![false,false,false]],![![true,true,true],![true,false,false],![true,false,true]]]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span5p22_0 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p22_1 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p22_2 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p22_3 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p22_4 p ha hb X h

#print axioms solution
