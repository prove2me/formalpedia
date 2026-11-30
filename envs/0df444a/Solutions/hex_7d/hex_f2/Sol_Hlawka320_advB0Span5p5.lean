-- Prove2me | solution 1 for Hlawka320.advB0Span5p5
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T14:02:22.137163+00:00
-- url     : https://prove2.me/submissions/833a2fda-6bf4-43e9-bcb2-a9695de8b978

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
private def cap_adv320B0Span5p5_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p5_0_0_valid : cap_adv320B0Span5p5_0_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p5_0_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p5_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(3066149/50000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p5_0_1_valid : cap_adv320B0Span5p5_0_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p5_0_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p5_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p5_0_2_valid : cap_adv320B0Span5p5_0_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p5_0_2) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p5_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(10452569/25000000:ℚ),(3066149/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p5_0_3_valid : cap_adv320B0Span5p5_0_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p5_0_3) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p5_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(831530256883/1250000000000:ℚ),(9956093/25000000:ℚ),(9956093/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p5_0_4_valid : cap_adv320B0Span5p5_0_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p5_0_4) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p5_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(10452569/25000000:ℚ),(4595667/20000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p5_0_5_valid : cap_adv320B0Span5p5_0_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p5_0_5) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p5_0 : ChartReplay 64 43 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 749241727555960839531103815762302948682171294449828818971529223873115831281523350518268753927925571915206305798080370815559432209673051158167791131184084211746141318269656324092281625188570320861979664829871044936260848565267324292402945690310295797328436421277554717972697323647127885716442993833902505819160002005183502061800430302421614985583283337249457814700035822201931526873295000867941541948581313839659821472808979488529386558597751821832244802091178437504520989249683893529965144162479693020736230511595526251843371460334728737800097239054365682564394233125945910808062620954858716979084688913670918606949559202663947272305560474556533126377936789576485140893173937777841537668394689246370978984846822897083301687162534503715657054422243252519470896073209265418902678106074289650137683409992757464446662667879048317138494272338392127740064570102041142191704308014875775761171854730693805325381409671589842143164954554929670801378102069052834095687239214955889004570655773661505296351218553264947934231203013609533841728914904374683934985297648068307009492202483373319498812780123967204215153584793709646 j.val
  caps := ![cap_adv320B0Span5p5_0_0,cap_adv320B0Span5p5_0_1,cap_adv320B0Span5p5_0_2,cap_adv320B0Span5p5_0_3,cap_adv320B0Span5p5_0_4,cap_adv320B0Span5p5_0_5]
  extra := asRow 0 0

private def leaf_adv320B0Span5p5_0_0 : ReplayLeaf 43 6 := (decodeReplayLeaf 12 13033457526227429305380618579520836049594320610291659550855317649754772560220365780037755491643824086003015857512955082994560753443748197930429004548747133971709647586241003980845678848 (-1977055058824607074251/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p5_0_1 : ReplayLeaf 43 6 := (decodeReplayLeaf 16 2583450251113412746409005508269297964491364947737211387679260540306323728692447275558710123442177404889029082462640631593706329031386010281880620438499328441606366018941330992491202763177653761910430308204126133344269740634731176279858095611117824 (-474223441767988473/125000000000000000:ℚ) true)
private def leaf_adv320B0Span5p5_0_2 : ReplayLeaf 43 6 := (decodeReplayLeaf 16 2413673695601760210369514317615595270088658225603870708307915553435184735436319972787626411555494706560732531378467142035679088361111359831085491866590659040232105262518159857621995127865391919136628049983461309617127330091648228188011043183485058 (-990069476175736771413/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p5_0_3 : ReplayLeaf 43 6 := (decodeReplayLeaf 16 2519832678929159787279421348094188500109560152388905508648234138681424890734618691910243299159268177637785197990678065355081226981333177758634277037219808315770904163773750475002030977711670311456211520649189846613198767071765281039854065251188992 (-244545939360365757/62500000000000000:ℚ) true)
private def leaf_adv320B0Span5p5_0_4 : ReplayLeaf 43 6 := (decodeReplayLeaf 16 2602229359323187065756223312333760361154451373293128324340852009851704923397357360769277645224828761717225618859781213095274709724239998726308559681354727054339322523038292985830022118496527018622649060556442235134719396860069187877638466934866176 (-238581310395619887/62500000000000000:ℚ) true)
private def leaf_adv320B0Span5p5_0_5 : ReplayLeaf 43 6 := (decodeReplayLeaf 16 1824567591828652188925226444662830746780518515764292378052951611757000389124562584971977034303235455754875972013359909995771302763243772257497086535692809730887065458857344308355098528518957124562417623381881730273119495117907253583640988091158658 (-48869921993269582989/12500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p5_0_6 : ReplayLeaf 43 6 := (decodeReplayLeaf 16 2572587300241241864190119705977978195053797696227344098431059056325950447901124484926320609960918897618833671153713577517299870952190815753557080197366367235635397013060177403027846812692782317622175748877854282753367485106947454739758896165945474 (-7828539198403474407/2000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p5_0_7 : ReplayLeaf 43 6 := (decodeReplayLeaf 16 2605328084608485206227786745891820182567929244098507874688809463439003094548311768613816779193501029423625379299800965243855380882126768545085019928189458971664356187592220426684824044426682394770824915429054185058646423769261989158862112009421060 (-477265246752842619/125000000000000000:ℚ) true)
private def leaf_adv320B0Span5p5_0_8 : ReplayLeaf 43 6 := (decodeReplayLeaf 16 1869863752481311988995695512132139198863011569962287908163570764715012259185471481951692269834427599282712263257622681122192801981314799850525640596616154991348869402501679443182572343283023017215692807128747464378393818589720810811826899238191365 (-123168373931186814273/31250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p5_0_9 : ReplayLeaf 43 6 := (decodeReplayLeaf 16 1819758312465869016279734200735678432174207125642865462439354515182048296539125312135452936252588153103563690728356153983460770696363783417350727725473374791459695824280600628177926518512551467153968681263107505490645896502079360683221314769297669 (-977378001714612021/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p5_0_10 : ReplayLeaf 43 6 := (decodeReplayLeaf 16 1758316206037273667389754862054541815285314153085176053184759166049712019142513722798225359786868411124625940568266675151160417771143174769709013332619142265850673497118066935044340828078085445460395896394483141337109214944026434347026080336642309 (-497188931101490529/125000000000000000:ℚ) true)

private def tree_adv320B0Span5p5_0 : ChartTree 43 6 :=
  .split 0 false
    (.split 1 false
      (.split 0 true
        (.split 1 true
          (.leaf leaf_adv320B0Span5p5_0_0)
          (.leaf leaf_adv320B0Span5p5_0_1))
        (.leaf leaf_adv320B0Span5p5_0_2))
      (.split 0 true
        (.split 1 true
          (.leaf leaf_adv320B0Span5p5_0_3)
          (.leaf leaf_adv320B0Span5p5_0_4))
        (.leaf leaf_adv320B0Span5p5_0_5)))
    (.split 1 true
      (.split 1 false
        (.split 0 true
          (.leaf leaf_adv320B0Span5p5_0_6)
          (.leaf leaf_adv320B0Span5p5_0_7))
        (.leaf leaf_adv320B0Span5p5_0_8))
      (.split 1 false
        (.leaf leaf_adv320B0Span5p5_0_9)
        (.leaf leaf_adv320B0Span5p5_0_10)))

private theorem support_adv320B0Span5p5_0 : ∀ j, ((model_adv320B0Span5p5_0.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p5_0_0_valid : leaf_adv320B0Span5p5_0_0.Valid model_adv320B0Span5p5_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p5_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false) leaf_adv320B0Span5p5_0_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p5_0_1_valid : leaf_adv320B0Span5p5_0_1.Valid model_adv320B0Span5p5_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p5_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_adv320B0Span5p5_0_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p5_0_2_valid : leaf_adv320B0Span5p5_0_2.Valid model_adv320B0Span5p5_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p5_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_adv320B0Span5p5_0_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p5_0_3_valid : leaf_adv320B0Span5p5_0_3.Valid model_adv320B0Span5p5_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p5_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true false).bisect 1 true false) leaf_adv320B0Span5p5_0_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p5_0_4_valid : leaf_adv320B0Span5p5_0_4.Valid model_adv320B0Span5p5_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p5_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true false).bisect 1 true true) leaf_adv320B0Span5p5_0_4 (by decide +kernel)
private theorem leaf_adv320B0Span5p5_0_5_valid : leaf_adv320B0Span5p5_0_5.Valid model_adv320B0Span5p5_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p5_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true true) leaf_adv320B0Span5p5_0_5 (by decide +kernel)
private theorem leaf_adv320B0Span5p5_0_6_valid : leaf_adv320B0Span5p5_0_6.Valid model_adv320B0Span5p5_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p5_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 1 false false).bisect 0 true false) leaf_adv320B0Span5p5_0_6 (by decide +kernel)
private theorem leaf_adv320B0Span5p5_0_7_valid : leaf_adv320B0Span5p5_0_7.Valid model_adv320B0Span5p5_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p5_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 1 false false).bisect 0 true true) leaf_adv320B0Span5p5_0_7 (by decide +kernel)
private theorem leaf_adv320B0Span5p5_0_8_valid : leaf_adv320B0Span5p5_0_8.Valid model_adv320B0Span5p5_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p5_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 1 false true) leaf_adv320B0Span5p5_0_8 (by decide +kernel)
private theorem leaf_adv320B0Span5p5_0_9_valid : leaf_adv320B0Span5p5_0_9.Valid model_adv320B0Span5p5_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p5_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false false) leaf_adv320B0Span5p5_0_9 (by decide +kernel)
private theorem leaf_adv320B0Span5p5_0_10_valid : leaf_adv320B0Span5p5_0_10.Valid model_adv320B0Span5p5_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p5_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true) leaf_adv320B0Span5p5_0_10 (by decide +kernel)

private theorem valid_adv320B0Span5p5_0 : tree_adv320B0Span5p5_0.Valid model_adv320B0Span5p5_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B0Span5p5_0_0_valid,leaf_adv320B0Span5p5_0_1_valid⟩,leaf_adv320B0Span5p5_0_2_valid⟩,⟨⟨leaf_adv320B0Span5p5_0_3_valid,leaf_adv320B0Span5p5_0_4_valid⟩,leaf_adv320B0Span5p5_0_5_valid⟩⟩,⟨⟨⟨leaf_adv320B0Span5p5_0_6_valid,leaf_adv320B0Span5p5_0_7_valid⟩,leaf_adv320B0Span5p5_0_8_valid⟩,⟨leaf_adv320B0Span5p5_0_9_valid,leaf_adv320B0Span5p5_0_10_valid⟩⟩⟩

theorem middlePrimal_replay_adv320B0Span5p5_0 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p5_0.orders model_adv320B0Span5p5_0.signs := by
    simpa only [model_adv320B0Span5p5_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p5_0.orders model_adv320B0Span5p5_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p5_0.orders model_adv320B0Span5p5_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p5_0.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p5_0_0_valid
    · exact cap_adv320B0Span5p5_0_1_valid
    · exact cap_adv320B0Span5p5_0_2_valid
    · exact cap_adv320B0Span5p5_0_3_valid
    · exact cap_adv320B0Span5p5_0_4_valid
    · exact cap_adv320B0Span5p5_0_5_valid
  have hExtra : model_adv320B0Span5p5_0.extra.eval (chartPoint p X)≤model_adv320B0Span5p5_0.extra.bound := by
    simp only [model_adv320B0Span5p5_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p5_0.signs i (model_adv320B0Span5p5_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p5_0 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p5_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p5_0 valid_adv320B0Span5p5_0
private def cap_adv320B0Span5p5_1_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(39062500081/39062500000:ℚ),(24185781/100000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p5_1_1_valid : cap_adv320B0Span5p5_1_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p5_1_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p5_1_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(4595667/20000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p5_1_5_valid : cap_adv320B0Span5p5_1_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p5_1_5) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p5_1 : ChartReplay 64 49 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 160594374722378428550543220935939735789469359299478567508604081776884930958028783281760280880513840319645847829160471772192906578293718071568073445447588069187658402913754190565646442559969607907256595446469201210649549759854768920049216311089300343582093718921663596675946908009765632571895974863084509475799335125546633902562044253956956557790984602429311700447260370358728255202913448020705747639731869338875699699282583196400770529622274011027961607855229817467278813778758498179724731619486056621993887093137799934631000013965238160617147487774837201522439427403680497917807641292606515832132272359420226008768836246375575708839394050105397304010159735890563132085521760749981778226132136737136146336458914205708084584028914720569898910468918032902951478767774156166144651549089590012088861777422202471552789658728121067401940846195322394098122356023498416669044175458069926968987002813005195919387338117938718544091330653309590220156672239942874662773964758743720234927986344554387162410423569502021575365785095279765781824907073835511030051015536345459768360375360416025698447197627261690938257208383824573013195156121858432647381599517346886358337605716571699025191682174465139792053424835189012697204595172663155330180048942032168086016131449143164921953986487 j.val
  caps := ![cap_adv320B0Span5p5_0_0,cap_adv320B0Span5p5_1_1,cap_adv320B0Span5p5_0_3,cap_adv320B0Span5p5_0_1,cap_adv320B0Span5p5_0_4,cap_adv320B0Span5p5_1_5]
  extra := asRow 0 0

private def leaf_adv320B0Span5p5_1_0 : ReplayLeaf 49 6 := (decodeReplayLeaf 12 11487666039146486490336667581949757024153234583793851792893392744520179914502622348329193576256954869881329260946348488063772035762877521508148627245019524770996337548451203981043761408 (-61974637645289324271/15625000000000000000:ℚ) true)
private def leaf_adv320B0Span5p5_1_1 : ReplayLeaf 49 6 := (decodeReplayLeaf 16 2375812657558005430942637347999738280212947618644503514438416177594337133013129543309477975876316191801654996135053332922881593688252314934655547788966342297930111383949378633978203707794249097186067263681139970474518023611719654360300532013056258 (-971427219890175921/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p5_1_2 : ReplayLeaf 49 6 := (decodeReplayLeaf 16 2434163670452195804429278136035768073208563431702339295865635136775171193950798509943482326845954632018220681573836953959066174494975953281804748480774505453174876325688077290551623909935566184179682252758243903417683351776717194486675821044629760 (-388708567660614543/100000000000000000:ℚ) true)
private def leaf_adv320B0Span5p5_1_3 : ReplayLeaf 49 6 := (decodeReplayLeaf 11 1724402998101906297070005858203418285905537687036427359636881600501407398406812832082790745842302173198818087370318385681640521732062065190073819041705695603972094230786 (-1875302283759090296277/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p5_1_4 : ReplayLeaf 49 6 := (decodeReplayLeaf 16 2583186083135372642487521410888809746743340921634838965280034407056863728596760802525951234908198704541931665126781276284970826264715014978816203880387807096059699144536618747320968002256493421657276518605461045780358283874797240082166513643749632 (-474213819134692161/125000000000000000:ℚ) true)
private def leaf_adv320B0Span5p5_1_5 : ReplayLeaf 49 6 := (decodeReplayLeaf 16 2602363527066717526988347302526078237384150870478960382433897292667556409196958861043645885372458333037383540779811431306609477747503650508026584730733628898372896515106014677880978574681260211595268808964090551014185930427043094592451329800208640 (-477077017205515593/125000000000000000:ℚ) true)
private def leaf_adv320B0Span5p5_1_6 : ReplayLeaf 49 6 := (decodeReplayLeaf 16 2111839718940059592441671025996439438657542151603214155863061580690630655271213901424513462951811618666684825499553840111256143605081249648312931904497908911113943616735448162588963386927428295825871141831033854033032055954641612279338000672555266 (-984612715192345533/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p5_1_7 : ReplayLeaf 49 6 := (decodeReplayLeaf 16 2589352329482179083996884707277923122547959499195364040722501835376874334448789109998828820143912144150354115807386611331032143875749967338288692321049790982240760602232252569058596032226314932991516772417287609194266886237465160675305786902933634 (-948401173279109097/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p5_1_8 : ReplayLeaf 49 6 := (decodeReplayLeaf 16 2656189823323433872082361710557862736451628272047895349747034064784906439445988210413609178290734555821117964980421741957105136808894149305576582934800361013351595567258290181662087551819473698417080601471341490840198351395328626838527507711066372 (-38312126336465751/10000000000000000:ℚ) true)
private def leaf_adv320B0Span5p5_1_9 : ReplayLeaf 49 6 := (decodeReplayLeaf 16 2178499234099207251788450802218439811541564716979861156171857350344056184062403377380089327713222524928539887994110559063465354294600768621348525187196675407482959659071169566432489439928873733512388528199425166630251772634415205000976885472755973 (-989027681341812783/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p5_1_10 : ReplayLeaf 49 6 := (decodeReplayLeaf 16 1833259713298950277956809543688221904623387718136513204935301488885244915502513590959581024098531324248524122265095716026607397756793922611816156905956594066110516054566918889583119467005180980593360171903933873357028613879608542428967134914936962 (-122111996098502358507/31250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p5_1_11 : ReplayLeaf 49 6 := (decodeReplayLeaf 16 1758962065747732814429182501568747112841556521219789855882763668890144583063357777940790575395477913777325485321878862860767346453956415127343757464941513420296890339599300152116918958719475260260218277939369752062293711096654524214312312148525316 (-994474196787858567/250000000000000000:ℚ) true)

private def tree_adv320B0Span5p5_1 : ChartTree 49 6 :=
  .split 0 true
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv320B0Span5p5_1_0)
          (.leaf leaf_adv320B0Span5p5_1_1))
        (.split 0 false
          (.leaf leaf_adv320B0Span5p5_1_2)
          (.leaf leaf_adv320B0Span5p5_1_3)))
      (.split 0 false
        (.split 1 false
          (.leaf leaf_adv320B0Span5p5_1_4)
          (.leaf leaf_adv320B0Span5p5_1_5))
        (.leaf leaf_adv320B0Span5p5_1_6)))
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv320B0Span5p5_1_7)
          (.leaf leaf_adv320B0Span5p5_1_8))
        (.leaf leaf_adv320B0Span5p5_1_9))
      (.split 0 false
        (.leaf leaf_adv320B0Span5p5_1_10)
        (.leaf leaf_adv320B0Span5p5_1_11)))

private theorem support_adv320B0Span5p5_1 : ∀ j, ((model_adv320B0Span5p5_1.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p5_1_0_valid : leaf_adv320B0Span5p5_1_0.Valid model_adv320B0Span5p5_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p5_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_adv320B0Span5p5_1_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p5_1_1_valid : leaf_adv320B0Span5p5_1_1.Valid model_adv320B0Span5p5_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p5_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B0Span5p5_1_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p5_1_2_valid : leaf_adv320B0Span5p5_1_2.Valid model_adv320B0Span5p5_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p5_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) leaf_adv320B0Span5p5_1_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p5_1_3_valid : leaf_adv320B0Span5p5_1_3.Valid model_adv320B0Span5p5_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p5_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) leaf_adv320B0Span5p5_1_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p5_1_4_valid : leaf_adv320B0Span5p5_1_4.Valid model_adv320B0Span5p5_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p5_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 1 false false) leaf_adv320B0Span5p5_1_4 (by decide +kernel)
private theorem leaf_adv320B0Span5p5_1_5_valid : leaf_adv320B0Span5p5_1_5.Valid model_adv320B0Span5p5_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p5_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 1 false true) leaf_adv320B0Span5p5_1_5 (by decide +kernel)
private theorem leaf_adv320B0Span5p5_1_6_valid : leaf_adv320B0Span5p5_1_6.Valid model_adv320B0Span5p5_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p5_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true) leaf_adv320B0Span5p5_1_6 (by decide +kernel)
private theorem leaf_adv320B0Span5p5_1_7_valid : leaf_adv320B0Span5p5_1_7.Valid model_adv320B0Span5p5_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p5_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_adv320B0Span5p5_1_7 (by decide +kernel)
private theorem leaf_adv320B0Span5p5_1_8_valid : leaf_adv320B0Span5p5_1_8.Valid model_adv320B0Span5p5_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p5_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B0Span5p5_1_8 (by decide +kernel)
private theorem leaf_adv320B0Span5p5_1_9_valid : leaf_adv320B0Span5p5_1_9.Valid model_adv320B0Span5p5_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p5_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true) leaf_adv320B0Span5p5_1_9 (by decide +kernel)
private theorem leaf_adv320B0Span5p5_1_10_valid : leaf_adv320B0Span5p5_1_10.Valid model_adv320B0Span5p5_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p5_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false false) leaf_adv320B0Span5p5_1_10 (by decide +kernel)
private theorem leaf_adv320B0Span5p5_1_11_valid : leaf_adv320B0Span5p5_1_11.Valid model_adv320B0Span5p5_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p5_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true) leaf_adv320B0Span5p5_1_11 (by decide +kernel)

private theorem valid_adv320B0Span5p5_1 : tree_adv320B0Span5p5_1.Valid model_adv320B0Span5p5_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B0Span5p5_1_0_valid,leaf_adv320B0Span5p5_1_1_valid⟩,⟨leaf_adv320B0Span5p5_1_2_valid,leaf_adv320B0Span5p5_1_3_valid⟩⟩,⟨⟨leaf_adv320B0Span5p5_1_4_valid,leaf_adv320B0Span5p5_1_5_valid⟩,leaf_adv320B0Span5p5_1_6_valid⟩⟩,⟨⟨⟨leaf_adv320B0Span5p5_1_7_valid,leaf_adv320B0Span5p5_1_8_valid⟩,leaf_adv320B0Span5p5_1_9_valid⟩,⟨leaf_adv320B0Span5p5_1_10_valid,leaf_adv320B0Span5p5_1_11_valid⟩⟩⟩

theorem middlePrimal_replay_adv320B0Span5p5_1 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p5_1.orders model_adv320B0Span5p5_1.signs := by
    simpa only [model_adv320B0Span5p5_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p5_1.orders model_adv320B0Span5p5_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p5_1.orders model_adv320B0Span5p5_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p5_1.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p5_0_0_valid
    · exact cap_adv320B0Span5p5_1_1_valid
    · exact cap_adv320B0Span5p5_0_3_valid
    · exact cap_adv320B0Span5p5_0_1_valid
    · exact cap_adv320B0Span5p5_0_4_valid
    · exact cap_adv320B0Span5p5_1_5_valid
  have hExtra : model_adv320B0Span5p5_1.extra.eval (chartPoint p X)≤model_adv320B0Span5p5_1.extra.bound := by
    simp only [model_adv320B0Span5p5_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p5_1.signs i (model_adv320B0Span5p5_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p5_1 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p5_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p5_1 valid_adv320B0Span5p5_1
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (16/5 : ℝ)≤p) (hb : p≤(13/4 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![false,false,true]],![![true,true,true],![true,true,true],![false,false,false]]]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span5p5_0 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p5_1 p ha hb X h

#print axioms solution
