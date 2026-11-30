-- Prove2me | solution 1 for Hlawka320.advB0Span5p65
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T16:38:20.482705+00:00
-- url     : https://prove2.me/submissions/277eecbb-2e8e-44c1-8aed-f38cb3627ff8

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
private def cap_adv320B0Span5p65_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p65_0_0_valid : cap_adv320B0Span5p65_0_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p65_0_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p65_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(39062500081/39062500000:ℚ),(24185781/100000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p65_0_1_valid : cap_adv320B0Span5p65_0_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p65_0_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p65_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(10452569/25000000:ℚ),(4595667/20000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p65_0_2_valid : cap_adv320B0Span5p65_0_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p65_0_2) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p65_0 : ChartReplay 64 10 3 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 1552212303013418208532542932236816456673446453493633062164946399337094325156138059696549648280313862767160400333879618563686078242715685905787645464830646085767786027932991870197231747886947509896540758969457861760234388459772606989263068352769950051858334205 j.val
  caps := ![cap_adv320B0Span5p65_0_0,cap_adv320B0Span5p65_0_1,cap_adv320B0Span5p65_0_2]
  extra := asRow 0 0

private def leaf_adv320B0Span5p65_0_0 : ReplayLeaf 10 3 := (decodeReplayLeaf 16 3453668539008517708469662805082450926149279853393994839870145400153356725547244607197627452708231168929883071253019837677897069519499107484598765989982965686399934231798109540275863085665913700460730627005943813960715282288763283802853052206743808 (-2486138809155033/625000000000000:ℚ) true)
private def leaf_adv320B0Span5p65_0_1 : ReplayLeaf 10 3 := (decodeReplayLeaf 16 3328928925088447494202313846775247708303088975060156014235939197310483421283663032033940113040234497134777370923588885159881173611463654400019708780810473906274482681390441172844526597733834022347415735003091052587623666389363737446632909999501570 (-383415115221992739963/100000000000000000000:ℚ) true)

private def tree_adv320B0Span5p65_0 : ChartTree 10 3 :=
  .split 0 false
    (.leaf leaf_adv320B0Span5p65_0_0)
    (.leaf leaf_adv320B0Span5p65_0_1)

private theorem support_adv320B0Span5p65_0 : ∀ j, ((model_adv320B0Span5p65_0.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p65_0_0_valid : leaf_adv320B0Span5p65_0_0.Valid model_adv320B0Span5p65_0 ((tailRatioRanges (1:ℚ)).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p65_0) (R:=(tailRatioRanges (1:ℚ)).bisect 0 false false) leaf_adv320B0Span5p65_0_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p65_0_1_valid : leaf_adv320B0Span5p65_0_1.Valid model_adv320B0Span5p65_0 ((tailRatioRanges (1:ℚ)).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p65_0) (R:=(tailRatioRanges (1:ℚ)).bisect 0 false true) leaf_adv320B0Span5p65_0_1 (by decide +kernel)

private theorem valid_adv320B0Span5p65_0 : tree_adv320B0Span5p65_0.Valid model_adv320B0Span5p65_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv320B0Span5p65_0_0_valid,leaf_adv320B0Span5p65_0_1_valid⟩

theorem middlePrimal_replay_adv320B0Span5p65_0 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p65_0.orders model_adv320B0Span5p65_0.signs := by
    simpa only [model_adv320B0Span5p65_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p65_0.orders model_adv320B0Span5p65_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p65_0.orders model_adv320B0Span5p65_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p65_0.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p65_0_0_valid
    · exact cap_adv320B0Span5p65_0_1_valid
    · exact cap_adv320B0Span5p65_0_2_valid
  have hExtra : model_adv320B0Span5p65_0.extra.eval (chartPoint p X)≤model_adv320B0Span5p65_0.extra.bound := by
    simp only [model_adv320B0Span5p65_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p65_0.signs i (model_adv320B0Span5p65_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p65_0 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p65_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p65_0 valid_adv320B0Span5p65_0
private def cap_adv320B0Span5p65_1_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p65_1_0_valid : cap_adv320B0Span5p65_1_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p65_1_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p65_1_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(3066149/50000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p65_1_4_valid : cap_adv320B0Span5p65_1_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p65_1_4) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p65_1 : ChartReplay 64 15 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 4208632402474316876322533560438731450169898694600791621186811564406641116334506956046898494820149609325310668165815903918411773854119930075590936181465232544828777157950003203826592300267295267066896383920856116564285635156652972727518004631545719897972639633220418554316552052011472303698143347392858157315598759655586627373850423511901142418084766701335892983942251445585938357260449937 j.val
  caps := ![cap_adv320B0Span5p65_1_0,cap_adv320B0Span5p65_0_0,cap_adv320B0Span5p65_0_1,cap_adv320B0Span5p65_0_2,cap_adv320B0Span5p65_1_4]
  extra := asRow 0 0

private def leaf_adv320B0Span5p65_1_0 : ReplayLeaf 15 5 := (decodeReplayLeaf 16 3453899210632805299838228908208327108908858230971767314459541835844233366317747173958062237914680694928611826208233601365034397632641078895047552316699266596017632987570652372205362738331883330397313267348439043358129619847647658917060738934309120 (-31078810518217473/7812500000000000:ℚ) true)
private def leaf_adv320B0Span5p65_1_1 : ReplayLeaf 15 5 := (decodeReplayLeaf 16 3170678397181067632959423859854614129300361852323671206962867041186718690483025240296834902425317775514319552171431111855662607289279399184690798405832262821514178434852208066004712339098799186084286664307576262274180032098480951643290611192119424 (-2282427070980393/625000000000000:ℚ) true)
private def leaf_adv320B0Span5p65_1_2 : ReplayLeaf 15 5 := (decodeReplayLeaf 16 3216711607850943907334031941076708049438354081862939055129722312908714583719959589733619154081664534078270702181925743008473452076995106199510204399407788576384731988379406013078168914941073311356560701480782567658338476067186184509209470060384386 (-370490285763476971113/100000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p65_1_3 : ReplayLeaf 15 5 := (decodeReplayLeaf 16 3304079319051614597731821000100496814980206652007443020330930176491018930017980803800238138944982616757983335537731456323897382094654511834920363391324448694654106749905701412516169840107037571192103725792473193011468843256971067046658936531521664 (-475691264280636567/125000000000000000:ℚ) true)

private def tree_adv320B0Span5p65_1 : ChartTree 15 5 :=
  .split 0 false
    (.split 0 true
      (.split 2 false
        (.leaf leaf_adv320B0Span5p65_1_0)
        (.leaf leaf_adv320B0Span5p65_1_1))
      (.leaf leaf_adv320B0Span5p65_1_2))
    (.leaf leaf_adv320B0Span5p65_1_3)

private theorem support_adv320B0Span5p65_1 : ∀ j, ((model_adv320B0Span5p65_1.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p65_1_0_valid : leaf_adv320B0Span5p65_1_0.Valid model_adv320B0Span5p65_1 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p65_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 0 true false).bisect 2 false false) leaf_adv320B0Span5p65_1_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p65_1_1_valid : leaf_adv320B0Span5p65_1_1.Valid model_adv320B0Span5p65_1 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p65_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 0 true false).bisect 2 false true) leaf_adv320B0Span5p65_1_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p65_1_2_valid : leaf_adv320B0Span5p65_1_2.Valid model_adv320B0Span5p65_1 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p65_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 0 true true) leaf_adv320B0Span5p65_1_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p65_1_3_valid : leaf_adv320B0Span5p65_1_3.Valid model_adv320B0Span5p65_1 ((tailRatioRanges (1:ℚ)).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p65_1) (R:=(tailRatioRanges (1:ℚ)).bisect 0 false true) leaf_adv320B0Span5p65_1_3 (by decide +kernel)

private theorem valid_adv320B0Span5p65_1 : tree_adv320B0Span5p65_1.Valid model_adv320B0Span5p65_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv320B0Span5p65_1_0_valid,leaf_adv320B0Span5p65_1_1_valid⟩,leaf_adv320B0Span5p65_1_2_valid⟩,leaf_adv320B0Span5p65_1_3_valid⟩

theorem middlePrimal_replay_adv320B0Span5p65_1 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p65_1.orders model_adv320B0Span5p65_1.signs := by
    simpa only [model_adv320B0Span5p65_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p65_1.orders model_adv320B0Span5p65_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p65_1.orders model_adv320B0Span5p65_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p65_1.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p65_1_0_valid
    · exact cap_adv320B0Span5p65_0_0_valid
    · exact cap_adv320B0Span5p65_0_1_valid
    · exact cap_adv320B0Span5p65_0_2_valid
    · exact cap_adv320B0Span5p65_1_4_valid
  have hExtra : model_adv320B0Span5p65_1.extra.eval (chartPoint p X)≤model_adv320B0Span5p65_1.extra.bound := by
    simp only [model_adv320B0Span5p65_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p65_1.signs i (model_adv320B0Span5p65_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p65_1 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p65_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p65_1 valid_adv320B0Span5p65_1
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
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![false,false,true]]]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span5p65_0 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p65_1 p ha hb X h

#print axioms solution
