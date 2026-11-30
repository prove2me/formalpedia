-- Prove2me | solution 1 for Hlawka330.b1r0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:14:50.791483+00:00
-- url     : https://prove2.me/submissions/67499fb5-2e7d-4094-85f3-182e8d30e321

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

section
open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalCutoff6
theorem total_eq (X : Fin 3 → Fin 3 → ℝ) : total X = X 0+X 1+X 2 := by
  simp [total,Fin.sum_univ_three]
end HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.MiddlePrimal
@[simp] theorem dot_unit (i : Fin 16) (z : Fin 16 → ℝ) : dotForm (unitForm i) z=z i := by
  simp only [dotForm,unitForm,apply_ite (fun r : ℚ => (r:ℝ)),Rat.cast_one,Rat.cast_zero,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

@[simp] theorem dot_add (a b : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (a+b) z=dotForm a z+dotForm b z := by
  simp only [dotForm,Pi.add_apply,Rat.cast_add,add_mul,Finset.sum_add_distrib]

@[simp] theorem dot_sub (a b : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (a-b) z=dotForm a z-dotForm b z := by
  simp only [dotForm,Pi.sub_apply,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib]

@[simp] theorem dot_neg (a : FrameForm) (z : Fin 16 → ℝ) : dotForm (-a) z= -dotForm a z := by
  simp only [dotForm,Pi.neg_apply,Rat.cast_neg,neg_mul,Finset.sum_neg_distrib]

@[simp] theorem dot_mul_const (k : ℚ) (a : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (fun i => k*a i) z=(k:ℝ)*dotForm a z := by
  simp only [dotForm,Rat.cast_mul,Finset.mul_sum,mul_assoc]

@[simp] theorem dot_coord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (coordForm i j) (chartPoint p X)=X i j := by
  rw [coordForm,dot_unit]
  fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem dot_total (p : ℝ) (X : Matrix3) (j : Fin 3) :
    dotForm (totalForm j) (chartPoint p X)=total X j := by
  simp only [totalForm,dot_add,dot_coord,total_eq,Pi.add_apply]

@[simp] theorem dot_pairCoord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (pairCoordForm i j) (chartPoint p X)=pair X i j := by
  simp only [pairCoordForm,dot_sub,dot_total,dot_coord,pair,Pi.sub_apply]

theorem positiveTailRanges {p k A d : ℝ} {X : Matrix3} {o : Fin 3 → Fin 3 → Fin 3}
    (hX : PositiveOrdered p k A d X o) {rho : ℚ} (h : SmallPairTails (rho:ℝ) X) :
    (tailRatioRanges rho).Contains X o (fun _ _ => true) := by
  intro i
  have hne (j : Fin 3) (hj : j≠0) : i≠o i j := by
    exact fun he => hj (((hX.1.permutation i).1 ((hX.2 i).trans he)).symm)
  have h₁ := h i (o i 1) (hne 1 (by decide))
  have h₂ := h i (o i 2) (hne 2 (by decide))
  have O := hX.1.ordered i
  simp only [tailRatioRanges,Rat.cast_zero,zero_mul,signedPair,signValue,if_true,one_mul,hX.2] at O ⊢
  exact ⟨O.1.trans O.2.1,h₁,O.1,h₂⟩
end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsRelative1073d320n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10223388075365, 10223388075368), (10448241481402, 10448241481405), (10674547409054, 10674547409057),
  (10902293351371, 10902293351374), (11131467092037, 11131467092040), (11362056694482, 11362056694485), (11594050491563, 11594050491566),
  (11827437075759, 11827437075762), (12062205289859, 12062205289862), (12298344218104, 12298344218107), (12535843177760, 12535843177763),
  (12774691711094, 12774691711097), (13014879577727, 13014879577730), (13256396747347, 13256396747350), (13499233392749, 13499233392752),
  (13743379883203, 13743379883206), (13988826778106, 13988826778109), (14235564820926, 14235564820929), (14483584933401, 14483584933404),
  (14732878209998, 14732878210001), (14983435912604, 14983435912607), (15235249465435, 15235249465438), (15488310450170, 15488310450173),
  (15742610601275, 15742610601278), (15998141801522, 15998141801525), (16254896077686, 16254896077689), (16512865596416, 16512865596419),
  (16772042660267, 16772042660270), (17032419703888, 17032419703891), (17293989290354, 17293989290357), (17556744107639, 17556744107642),
  (17820676965228, 17820676965231), (18085780790842, 18085780790845), (18352048627299, 18352048627302), (18619473629479, 18619473629482),
  (18888049061405, 18888049061408), (19157768293426, 19157768293429), (19428624799497, 19428624799500), (19700612154563, 19700612154566),
  (19973724032026, 19973724032029), (20247954201300, 20247954201303), (20523296525456, 20523296525459), (20799744958941, 20799744958944),
  (21077293545369, 21077293545372), (21355936415399, 21355936415402), (21635667784669, 21635667784672), (21916481951804, 21916481951807),
  (22198373296488, 22198373296491), (22481336277595, 22481336277598), (22765365431381, 22765365431384), (23050455369737, 23050455369740),
  (23336600778485, 23336600778488), (23623796415739, 23623796415742), (23912037110310, 23912037110313), (24201317760160, 24201317760163),
  (24491633330900, 24491633330903), (24782978854342, 24782978854345), (25075349427081, 25075349427084), (25368740209131, 25368740209134),
  (25663146422589, 25663146422592), (25958563350350, 25958563350353), (26254986334846, 26254986334849), (26552410776832, 26552410776835),
  (26850832134198, 26850832134201)
]

def supportGridRelative1073d320n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative1073d320n64[i.val]!⟩

theorem supportGridValidRelative1073d320n64 : supportGridRelative1073d320n64.Valid (1073/753:ℚ) (1073/753:ℚ) := by
  decide +kernel


end HlawkaSchatten.MiddlePrimal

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
private def cap_relativeHlawka330Band1Box0000_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(225191/100000000:ℚ),(225191/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0000_0_valid : cap_relativeHlawka330Band1Box0000_0.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0000_0) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0000_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000002507/10000000000000:ℚ),(44183/100000000:ℚ),(225191/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0000_1_valid : cap_relativeHlawka330Band1Box0000_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0000_1) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(37004799/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37004799/400000000000:ℚ),(9432971963/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0000_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9997737408757/10000000000000:ℚ),(203099/50000000:ℚ),(28147/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0000_2_valid : cap_relativeHlawka330Band1Box0000_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0000_2) (p:=(67/20:ℚ)) (caps:=![⟨(37004799/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37004799/400000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0000_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9977014706391/10000000000000:ℚ),(1032007/50000000:ℚ),(112521/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0000_3_valid : cap_relativeHlawka330Band1Box0000_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0000_3) (p:=(67/20:ℚ)) (caps:=![⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0000_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(572301/50000000:ℚ),(225191/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0000_4_valid : cap_relativeHlawka330Band1Box0000_4.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0000_4) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0000_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977014706579/10000000000000:ℚ),(1143849/100000000:ℚ),(1032007/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0000_5_valid : cap_relativeHlawka330Band1Box0000_5.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0000_5) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0000_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(572301/50000000:ℚ),(572301/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0000_6_valid : cap_relativeHlawka330Band1Box0000_6.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0000_6) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0000 : ChartReplay 64 107 7 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1073d320n64 (by decide) (1073/753:ℚ) 3327160282057051003307596311969233153091294755752077938430074863598063514449854711318204691933193951542484829120335452430758154773553230869154916348859563792333389055823476521647877472843641205133946208217981041377889406667081522873464883014391820663061814109397267668777351793950855981120738866893856094933887443095485716804837044695774345806446428101978762534242484353354260271870888052586954499977641901183196609964046229007518802997429096437038370517397281331684071678493029958198787973741677534880820997077029410323704814017893704276412973101741288648853884900237480097266291795446530078844920521032529793066793416427559565791432206682132745797415688378872650627916174985412900106783150013002432062254913922277343565592821201599822792135565263698106977023126853268287328089516563324890566765297259084379805718854790640287685879305089431844457020514287500931559778378933435811480273613298573867312081463481179886267347792355676322000578336984676457477050250967792362292828482860084680787520725720727469030535300995863214700818462149979769023807947131714890694441431761601747074479016536447569347203134810718635695573747517831745158071654819672624306882182330184975171508249914198709227900762239583689355652957229288091826093750586181149526867232155654961933910746331711147506292948794161476962119505934006815633311335419350256457817401103222908912772295834633388774779085440370880834405139785957723752753646422285281105018481098843018535154919869377367084049904715074471135164284224984912722132255274032046450116435176274976978481472690457703670711360205806231376047736608312860423290464456143495989189212471791080325930751851802087574401120303731804651105840198311802856154487739882664839700473079728513748148468653337688730244870392109600872026889271975617961596188229673275144102395140492912839849812267507447179227703195140460355909171805434388022226393500323152557572589816995252895507199885858777810886634259505264033662068033493853056865996220415271071547505869857959907718021361502362877301643268515851897150821294691832114486693372128020653411490070124237351873154298703662139631727299652352982494973470844373982570645466568343849584569909797453789684374754966256965945139350113149919862867913916102300134923259133301851257929251278507513396116587260790635994393002796295232883428476155114516010240689086239500899827300444668539251719070745494997307192207019638103020199747289638073077807388911022467625576073320781357130176358393667530439384355247101157172751450717320508302581897846428383598430558147201817990567514571389157748419842457855311176118140304239699635280999762122464109376005397683487708832214287958116873105684956399024467484779861787365066164850004485381060928431190938883543845893811410940088260872301360055119489946557285957187069750803503 j.val
  caps := ![cap_relativeHlawka330Band1Box0000_0,cap_relativeHlawka330Band1Box0000_1,cap_relativeHlawka330Band1Box0000_2,cap_relativeHlawka330Band1Box0000_3,cap_relativeHlawka330Band1Box0000_4,cap_relativeHlawka330Band1Box0000_5,cap_relativeHlawka330Band1Box0000_6]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0000_0 : ReplayLeaf 107 7 := (decodeReplayLeaf 16 3736397846865143953047070056752666868200879876702738162499178552172495032744204939361693128808562053162882459136923065651792845959021676154238246735949569030139175017031966456812895748346884221312900575082374917551148807084986914290165180927574272 (-1075865098891130157/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0000_1 : ReplayLeaf 107 7 := (decodeReplayLeaf 16 3736282042208236105332957013903483604105020622584323364950399258839879840555647616141496780340067532873299861439987513139261920120954603625590325184393810272135392644336963085471896729980537158748683347288648839616521543965123132095118285304496384 (-268957937151884997/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0000_2 : ReplayLeaf 107 7 := (decodeReplayLeaf 16 3736783445637270554339413422724874648967839655038018458269424647877481978724851301696781878567912469870415876119351749319262806170904741600534558037508475971855256340036351556154168734692762691734215181913846833755448549512978473989428283384230017 (-537988063499530887/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0000_3 : ReplayLeaf 107 7 := (decodeReplayLeaf 16 3737326419968785459272431239622853730693120507014283835535882868636872246505904008251232085102680498851411447707276795482236939611242240979185478009582109913320647832560420490489361427045957110933763706114741845527625074445464050447999593567748354 (-538066232577685557/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0000_4 : ReplayLeaf 107 7 := (decodeReplayLeaf 16 3737100410745214583299306961264568274528949338866727043950279752469623770543213125518969791754591511634673969938915848970360831952453183998977270094217594903974494525575611736715395046360418618315740122969185235207295920300781732643980151265689856 (-269016850935999057/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0000_5 : ReplayLeaf 107 7 := (decodeReplayLeaf 16 3737018076395127423314501029667849112427277279155693337748095304098930765487512331854025555827642795708519091332744851243546958330307863788113153206484168024032483833847348960900319881116232958929901836324416851479117804849203824347424753438949632 (-538021854399458181/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0000_6 : ReplayLeaf 107 7 := (decodeReplayLeaf 16 3736803371539775354184937934121697274306706433684107585339032471366428437729488582235839288870862394761898203957127550813865297861497202914227906529322060641496952660758463717212888353085111529633386118639790152066710748673031597600642436759552256 (-215196374938263513/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0000_7 : ReplayLeaf 107 7 := (decodeReplayLeaf 16 3737419641936189189378942664636496108192676390776669795079663596386490023044474693788586031856167439192053128051078589909605375872383813825866339074427509320748040781657793405549162208334827761425312480005591922490987357278194235556385599721603200 (-1076159326105130481/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0000_8 : ReplayLeaf 107 7 := (decodeReplayLeaf 16 3737047222911340126176886967220279217888977334134174694572364744824204048356225555015288192496214851752349231664285509699539689039386647452402184468264715205209019569370755211198716119107819856096421453021557353178256742272985425209716060030759040 (-1076052073455850407/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0000_9 : ReplayLeaf 107 7 := (decodeReplayLeaf 16 3736733253200504425730081005339653536317551688224076040757817338151940492879569714347989175884815633058457186087809798136379919947220264290391037578979382882572318222181054071785085721182512182719098258566701010382094634290374679396649232084914306 (-1075961687727884241/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0000_10 : ReplayLeaf 107 7 := (decodeReplayLeaf 16 3736372503200912976970944127712170060003890056624326353986769217207795167218469560637160341125583334695778501814930994840952201172087740301912659377165493129786446734603340176596837087747764698550075550268503725530725174130545257751617853777543298 (-2689644505707909/625000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0000_11 : ReplayLeaf 107 7 := (decodeReplayLeaf 16 3735998469266319105552611709632246797508604767734643608545597468117958663098903479771636241323477376594625506901238055469979572171216174453242850574321267781147803578438545083090284664002309016836642858578717145292572001470434476714982810417889542 (-1075750106884671249/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0000_12 : ReplayLeaf 107 7 := (decodeReplayLeaf 16 3736894796268913370930291091531958416482545418542402297253492834785288949157357280637815732496502665418651635485113063873962647199686740494029146921928823193816389080627499720083434047729732712851699577564618586744699916811336326331619238849544452 (-1076008201122414201/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0000_13 : ReplayLeaf 107 7 := (decodeReplayLeaf 16 3732872003999102607074454751766903931152491486177944953113174173713020956754594222089551775083110543228026655886648343355042150889739516636560787827241753388259438335722917115357296924853849237184220465618526815649256545834542704859391144248512642 (-537424931467558107/125000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0000 : ChartTree 107 7 :=
  .split 1 true
    (.split 2 true
      (.split 0 true
        (.split 0 false
          (.split 2 false
            (.split 1 false
              (.split 2 false
                (.leaf leaf_relativeHlawka330Band1Box0000_0)
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band1Box0000_1)
                  (.split 0 false
                    (.leaf leaf_relativeHlawka330Band1Box0000_2)
                    (.leaf leaf_relativeHlawka330Band1Box0000_3))))
              (.leaf leaf_relativeHlawka330Band1Box0000_4))
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band1Box0000_5)
              (.leaf leaf_relativeHlawka330Band1Box0000_6)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0000_7)
            (.leaf leaf_relativeHlawka330Band1Box0000_8)))
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band1Box0000_9)
          (.leaf leaf_relativeHlawka330Band1Box0000_10)))
      (.leaf leaf_relativeHlawka330Band1Box0000_11))
    (.split 0 true
      (.leaf leaf_relativeHlawka330Band1Box0000_12)
      (.leaf leaf_relativeHlawka330Band1Box0000_13))

private def supportIndex_relativeHlawka330Band1Box0000 {n : ℕ} (start : ℕ) (h : start+n≤107)
    (j : Fin n) : Fin 107 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0000_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0000.support (supportIndex_relativeHlawka330Band1Box0000 0 (by decide) j)).witness).Valid supportGridRelative1073d320n64 (1073/753:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0000_through107 : ∀ j : Fin 43, ((model_relativeHlawka330Band1Box0000.support (supportIndex_relativeHlawka330Band1Box0000 64 (by decide) j)).witness).Valid supportGridRelative1073d320n64 (1073/753:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0000 : ∀ j, ((model_relativeHlawka330Band1Box0000.support j).witness).Valid supportGridRelative1073d320n64 (1073/753:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0000 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0000_through64 a
    rwa [hEq] at hValid
  by_cases ht107 : j.val<107
  · let a : Fin 43 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0000 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0000_through107 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0000_0_valid : leaf_relativeHlawka330Band1Box0000_0.Valid model_relativeHlawka330Band1Box0000 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0000) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0000_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0000_1_valid : leaf_relativeHlawka330Band1Box0000_1.Valid model_relativeHlawka330Band1Box0000 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0000) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band1Box0000_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0000_2_valid : leaf_relativeHlawka330Band1Box0000_2.Valid model_relativeHlawka330Band1Box0000 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0000) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band1Box0000_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0000_3_valid : leaf_relativeHlawka330Band1Box0000_3.Valid model_relativeHlawka330Band1Box0000 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0000) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band1Box0000_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0000_4_valid : leaf_relativeHlawka330Band1Box0000_4.Valid model_relativeHlawka330Band1Box0000 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0000) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band1Box0000_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0000_5_valid : leaf_relativeHlawka330Band1Box0000_5.Valid model_relativeHlawka330Band1Box0000 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0000) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band1Box0000_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0000_6_valid : leaf_relativeHlawka330Band1Box0000_6.Valid model_relativeHlawka330Band1Box0000 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0000) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka330Band1Box0000_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0000_7_valid : leaf_relativeHlawka330Band1Box0000_7.Valid model_relativeHlawka330Band1Box0000 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0000) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) leaf_relativeHlawka330Band1Box0000_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0000_8_valid : leaf_relativeHlawka330Band1Box0000_8.Valid model_relativeHlawka330Band1Box0000 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0000) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka330Band1Box0000_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0000_9_valid : leaf_relativeHlawka330Band1Box0000_9.Valid model_relativeHlawka330Band1Box0000 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0000) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band1Box0000_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0000_10_valid : leaf_relativeHlawka330Band1Box0000_10.Valid model_relativeHlawka330Band1Box0000 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0000) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band1Box0000_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0000_11_valid : leaf_relativeHlawka330Band1Box0000_11.Valid model_relativeHlawka330Band1Box0000 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0000) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0000_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0000_12_valid : leaf_relativeHlawka330Band1Box0000_12.Valid model_relativeHlawka330Band1Box0000 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0000) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false) leaf_relativeHlawka330Band1Box0000_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0000_13_valid : leaf_relativeHlawka330Band1Box0000_13.Valid model_relativeHlawka330Band1Box0000 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0000) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band1Box0000_13 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0000 : tree_relativeHlawka330Band1Box0000.Valid model_relativeHlawka330Band1Box0000 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0000_0_valid,⟨leaf_relativeHlawka330Band1Box0000_1_valid,⟨leaf_relativeHlawka330Band1Box0000_2_valid,leaf_relativeHlawka330Band1Box0000_3_valid⟩⟩⟩,leaf_relativeHlawka330Band1Box0000_4_valid⟩,⟨leaf_relativeHlawka330Band1Box0000_5_valid,leaf_relativeHlawka330Band1Box0000_6_valid⟩⟩,⟨leaf_relativeHlawka330Band1Box0000_7_valid,leaf_relativeHlawka330Band1Box0000_8_valid⟩⟩,⟨leaf_relativeHlawka330Band1Box0000_9_valid,leaf_relativeHlawka330Band1Box0000_10_valid⟩⟩,leaf_relativeHlawka330Band1Box0000_11_valid⟩,⟨leaf_relativeHlawka330Band1Box0000_12_valid,leaf_relativeHlawka330Band1Box0000_13_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0000 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(1073/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0000.orders model_relativeHlawka330Band1Box0000.signs := by
    simpa only [model_relativeHlawka330Band1Box0000,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0000.orders model_relativeHlawka330Band1Box0000.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0000.orders model_relativeHlawka330Band1Box0000.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0000.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0000_0_valid
    · exact cap_relativeHlawka330Band1Box0000_1_valid
    · exact cap_relativeHlawka330Band1Box0000_2_valid
    · exact cap_relativeHlawka330Band1Box0000_3_valid
    · exact cap_relativeHlawka330Band1Box0000_4_valid
    · exact cap_relativeHlawka330Band1Box0000_5_valid
    · exact cap_relativeHlawka330Band1Box0000_6_valid
  have hExtra : model_relativeHlawka330Band1Box0000.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0000.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0000,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0000.signs i (model_relativeHlawka330Band1Box0000.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0000 p (67/20 : ℝ) (1073/320:ℚ) (1073/753:ℚ) supportGridRelative1073d320n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1073d320n64,support_relativeHlawka330Band1Box0000,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0000 valid_relativeHlawka330Band1Box0000
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (67/20 : ℝ)≤p) (hb : p≤(1073/320 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0000 p ha hb X h he ht

#print axioms solution
