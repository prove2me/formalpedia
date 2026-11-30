-- Prove2me | solution 1 for Hlawka330.b0r29
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:09:42.32979+00:00
-- url     : https://prove2.me/submissions/d41a1a28-28c3-409e-a189-59fa0059efb8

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

def gridExponentsRelative531d160n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10224386715058, 10224386715061), (10450267204068, 10450267204071), (10677628551779, 10677628551782),
  (10906458146352, 10906458146355), (11136743667857, 11136743667860), (11368473077369, 11368473077372), (11601634606625, 11601634606628),
  (11836216748199, 11836216748202), (12072208246166, 12072208246169), (12309598087229, 12309598087232), (12548375492264, 12548375492267),
  (12788529908283, 12788529908286), (13030051000761, 13030051000764), (13272928646332, 13272928646335), (13517152925813, 13517152925816),
  (13762714117546, 13762714117549), (14009602691036, 14009602691039), (14257809300874, 14257809300877), (14507324780924, 14507324780927),
  (14758140138757, 14758140138760), (15010246550325, 15010246550328), (15263635354862, 15263635354865), (15518298049991, 15518298049994),
  (15774226287037, 15774226287040), (16031411866528, 16031411866531), (16289846733879, 16289846733882), (16549522975245, 16549522975248),
  (16810432813539, 16810432813542), (17072568604605, 17072568604608), (17335922833538, 17335922833541), (17600488111140, 17600488111143),
  (17866257170518, 17866257170521), (18133222863799, 18133222863802), (18401378158974, 18401378158977), (18670716136853, 18670716136856),
  (18941229988133, 18941229988136), (19212913010563, 19212913010566), (19485758606225, 19485758606228), (19759760278892, 19759760278895),
  (20034911631489, 20034911631492), (20311206363642, 20311206363645), (20588638269303, 20588638269306), (20867201234463, 20867201234466),
  (21146889234934, 21146889234937), (21427696334211, 21427696334214), (21709616681400, 21709616681403), (21992644509218, 21992644509221),
  (22276774132047, 22276774132050), (22561999944066, 22561999944069), (22848316417427, 22848316417430), (23135718100498, 23135718100501),
  (23424199616156, 23424199616159), (23713755660134, 23713755660137), (24004380999418, 24004380999421), (24296070470695, 24296070470698),
  (24588818978843, 24588818978846), (24882621495469, 24882621495472), (25177473057493, 25177473057496), (25473368765765, 25473368765768),
  (25770303783733, 25770303783736), (26068273336139, 26068273336142), (26367272707761, 26367272707764), (26667297242183, 26667297242186),
  (26968342340610, 26968342340613)
]

def supportGridRelative531d160n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative531d160n64[i.val]!⟩

theorem supportGridValidRelative531d160n64 : supportGridRelative531d160n64.Valid (531/371:ℚ) (531/371:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (53/16 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (581888969909/2500000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1605186443587/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (3081888969909/2500000000000 : ℝ) ^ (53/16 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3081888969909/2500000000000:ℚ)) (y:=(2:ℚ)) (p:=(53/16:ℚ)) ⟨3081888969909, 2500000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13932742323223/10000000000000 : ℝ) ^ (53/16 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13932742323223/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(53/16:ℚ)) ⟨13932742323223, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (53/16 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(70169279/58300000:ℚ),(258358449/116600000:ℚ),(22401/31250:ℚ),(581888969909/2500000000000:ℚ),(1605186443587/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band0Box0290_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004569/10000000000000:ℚ),(246203/100000000:ℚ),(304783/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0290_0_valid : cap_relativeHlawka330Band0Box0290_0.Valid (53/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0290_0) (p:=(53/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1583056097/156250000000:ℚ)⟩,⟨(10197986157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10197986157/10000000000000:ℚ),(1583056097/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0290_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000004569/10000000000000:ℚ),(246203/100000000:ℚ),(246203/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0290_1_valid : cap_relativeHlawka330Band0Box0290_1.Valid (53/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0290_1) (p:=(53/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10197986157/10000000000000:ℚ)⟩,⟨(10197986157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10197986157/10000000000000:ℚ),(10197986157/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0290_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9975676796137/10000000000000:ℚ),(109603/5000000:ℚ),(61507/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0290_2_valid : cap_relativeHlawka330Band0Box0290_2.Valid (53/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0290_2) (p:=(53/16:ℚ)) (caps:=![⟨(10197986157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10197986157/10000000000000:ℚ),(10197986157/10000000000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(10197986157/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0290_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000004569/10000000000000:ℚ),(304783/25000000:ℚ),(246203/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0290_3_valid : cap_relativeHlawka330Band0Box0290_3.Valid (53/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0290_3) (p:=(53/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10197986157/10000000000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(10197986157/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0290_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9975676792069/10000000000000:ℚ),(1218269/100000000:ℚ),(109603/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0290_4_valid : cap_relativeHlawka330Band0Box0290_4.Valid (53/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0290_4) (p:=(53/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10197986157/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1583056097/156250000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(10197986157/10000000000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(1583056097/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0290_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(304783/25000000:ℚ),(304783/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0290_5_valid : cap_relativeHlawka330Band0Box0290_5.Valid (53/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0290_5) (p:=(53/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1583056097/156250000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(1583056097/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0290_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2487847542969/2500000000000:ℚ),(2190509/100000000:ℚ),(2190509/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0290_6_valid : cap_relativeHlawka330Band0Box0290_6.Valid (53/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0290_6) (p:=(53/16:ℚ)) (caps:=![⟨(10197986157/10000000000000:ℚ),(10197986157/10000000000000:ℚ)⟩,⟨(10197986157/10000000000000:ℚ),(1583056097/156250000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(10197986157/10000000000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(1583056097/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0290_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9975676792069/10000000000000:ℚ),(109603/5000000:ℚ),(1218269/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0290_7_valid : cap_relativeHlawka330Band0Box0290_7.Valid (53/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0290_7) (p:=(53/16:ℚ)) (caps:=![⟨(10197986157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10197986157/10000000000000:ℚ),(1583056097/156250000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(1583056097/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0290 : ChartReplay 64 147 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative531d160n64 (by decide) (531/371:ℚ) 11707056581747024148166378521150902765961964148325436042082446530270517724135687005427540292567335853712878816127253830645906830559234603624903667401990969105237353198132819112155000354617940112910669768692379639072428798679492014793844959158216276429080928401654270280972563914027093356273368068905505663821022934972366033281148948752125320597578826639444428532683647167042423203014174275442875263713145697013664045875452135991162168168928630270247321765169705196919878948123639950344099258692411234607605333931048804326787860020819231354711447676479655480014457693485044965238880144093669240560083500777360516933216622687590215672155857892348047975625515000295718731130161703893129616004407895197447717674513577083256420692136174636433756106035321577842970803498259403230264617095661827822984493315684756963986248823312024488376251041096677887187692351363413966378973435403956374095099196688114049939191059316098065326327524649923439827958083714770421182058981239539989434416991259687576136367075364115696088067381537584194085825420541043958552882735738885295890053170662017299826453683991200080998657018212431092253413539701361318831413072983663823925606569297872029435366370322489670728822737499162159808558574748455117038502162866252061322365675665884460755738833058436465165019611648124631903627044731832031298857423368143461034641104360044007427180482820101213343217301606191068031882000380134858033619156728421453588686107635530530260932528557617234858678751440003510169503266392390350596702046474565677992516877275878677043336563867766180151933305001407769251252450541474086360950060619501831399847941843030006728844096995300792413538955067296925721151924503896315226237366500381420554712423268883460548441444308483256575810477429635014051672347541770303901125300340062093393998369932727273550837842249461527782617198137964504269100142691389090241391957133453319028016998062874411967319300071440296108546923327448100989599615613165383708494063572580567977794855878261057578226749371848511933589724550308349944623418291365291561731922639754646716453698453550765588248239391791071221063502648288423181208148557596910531178568452188420611448221681054521062841889329451328410617758279241813112168053935538246720995631321777535343024746311795163193196746235740502512670702067061550450755122992031142408104368382208340062820400543997310928397595156337401160350391236817628265212931801361427917277832537050208651012730612659022963171741660317918798827396303068214012534440180795686461941825095259666332726461966300772318206258186750263002210765255933961037281808143708036175875759775087660009606334526129246611183185805997897080676981496425862841505770454310952369842412369271361396553225070262534620325423794763753652007832129134300397020432973723194863645109647537732428503684437126327028168227341631528822581912832278335744662669500065775754465343145519581536917916799809445773280279354244450866825029583913859700255688317890238205990795087594837987277067474860402553783012380684902987765271238073146260135214599755418572804966678378793602025529844017716176107878351851877071644762871089141425027125481075549645230033694132253610938590445656836036710497587384625872507881784154137746467394530056218935787635746433698997262797021130026618395439848728065955653231515201940693812053910264442460155797977499912406756928404367380203854568242976482987728858543660004109024637501994471645240673363443499856462332631593949573879695708478289574390144125188778321229341350755062227041211393591807073098804804409349982977803340116737137226772628831538454912000199522949377723726454879591194306662511870011978228972882102603841549606687504282738307337754389744869962863308060486014398170108485292519625960483752157561553948766379136819427531550025942293257560289397962647908001857815306751106902531870950726046550 j.val
  caps := ![cap_relativeHlawka330Band0Box0290_0,cap_relativeHlawka330Band0Box0290_1,cap_relativeHlawka330Band0Box0290_2,cap_relativeHlawka330Band0Box0290_3,cap_relativeHlawka330Band0Box0290_4,cap_relativeHlawka330Band0Box0290_5,cap_relativeHlawka330Band0Box0290_6,cap_relativeHlawka330Band0Box0290_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0290_0 : ReplayLeaf 147 8 := (decodeReplayLeaf 16 3665136672433231735073643820089770117192496283721768497713389384838902635295214940453979048875279695091745577684699393806908109955666792114416207115134398569554350270185212256095330815521773991731121916773002442771855858925813085424511670533197953 (-24610669142649945231/5830000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0290_1 : ReplayLeaf 147 8 := (decodeReplayLeaf 16 3664940825556197044778083283586686540903403235198387111814209820855712557951836233611223272024894594801617750742872459054129553695436474009580188223308551528579360216566470203031691272147561833870297789572781757212519298884717010355420805406679169 (-1230467724220409711835003/291500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0290_2 : ReplayLeaf 147 8 := (decodeReplayLeaf 16 3665197752487314070402527844029278620292739592058025409701802516684261748941273805645014949501806452901954156112804685416739948724730960716898192848794876886518270315030801292946278447111447065665499965707466162061733796313905062748250486795968641 (-615276980500252789252389/145750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0290_3 : ReplayLeaf 147 8 := (decodeReplayLeaf 16 3665061969834038539842756546117162621823298781498427359840756268046343549374741347326299878101082073891645374619273154305545669765357248304426521150354652223362400793036047761363368247532981932676333930022726199360324605212322002346860760557453441 (-12305084093744434623/2915000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0290_4 : ReplayLeaf 147 8 := (decodeReplayLeaf 16 3649697171530143611578896835320101685384016196140199099930598670422666545095421342446729528431575302340963238917718566200883982120227039425107363069773230831804754109162368960729429245969533550671106187449835420082909085117339856512827395062407297 (-1225349820472549782510111/291500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0290_5 : ReplayLeaf 147 8 := (decodeReplayLeaf 16 3665110885971167090378915549619142693921436729468889033245151819199250399535492733727672157339569903246882707751888752444997907039619346228329801589374599060979766794543736253760321277362695832408404440834326313110854173724703268995890430181445761 (-123052482743419175022333/29150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0290_6 : ReplayLeaf 147 8 := (decodeReplayLeaf 16 3664355941712094552929898882557238398478389338436717932438059789542570197091972272008110481845027135262888399390626884484502251960712324009936886379125262861580250888343893759742269267662699702798003520822618128921361602324473768801763452478787842 (-615135666318038366047611/145750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0290_7 : ReplayLeaf 147 8 := (decodeReplayLeaf 16 3663821380539414961088575567359601498189224583560955910026755233643953316396209366289111572282078200642425309998181085813828449765980098201640144212219268911889249118216652551236425071267238669050632095942570349201424187322877983091028264388628738 (-1230091882454244088867617/291500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0290_8 : ReplayLeaf 147 8 := (decodeReplayLeaf 16 3664776755935444395454774533759911614692488554817496378535169862653890063710129251300889829221762515272665395067710050003293280834052901344478392636095472573084198822606186187312143304589471916818553634635594937905680671917104428665202038075003138 (-615206330698621321991307/145750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0290_9 : ReplayLeaf 147 8 := (decodeReplayLeaf 16 3664314605231996930456007600620455749113250788821288547378258082307648822993552470679371292958371036143230806257542270999473325000997490553544162997301386287937934431894905576065987919199427703020278113131202040185466868882794376685833050652905730 (-615128736578694450810003/145750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0290_10 : ReplayLeaf 147 8 := (decodeReplayLeaf 16 3663689635160503033176126412948230055399898734730106832321528399115288259834802283258737940140133322751591659422911934229281981264235887504894639665230768764324451916439720225104368116696215672350012917538455294427056505194906131604793821974843522 (-307511916435854291994711/72875000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0290_11 : ReplayLeaf 147 8 := (decodeReplayLeaf 16 3663558671189531766582985980928487590437158455988872181553725944887592226302255620869163431198646455289349222376365196389199871549497296668200623456320509026251706362044015717845708525855951811304886845842767372676613991061096173229878600309903622 (-1230003678309641600947611/291500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0290_12 : ReplayLeaf 147 8 := (decodeReplayLeaf 16 3664032074167334782184166820008618062817838226574819754339855817307508214565067026432991072619217537668557548003509292269012251091903322713225230176877805336318147133951645630947888224782848540534432998752287929184701026901889889201029510206328962 (-1230162632942818546935003/291500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0290_13 : ReplayLeaf 147 8 := (decodeReplayLeaf 16 3663912362470719993561068068305915421613762433018538760811768773792306830353022681385910902894072826122645395491550602309866094984760609687074687839180201679679036903285461648572914669061809420705385327386350894102145711087267322554569699013251202 (-1230122406170117090063847/291500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0290_14 : ReplayLeaf 147 8 := (decodeReplayLeaf 16 3664035382127619978101876389237846882330274349060474473384211024220148975407903892156519815004927976729292684958669526407461841102393176866246644968879770041159316178102741211569499087040556724691954119883144796835797328889812360523054503233294599 (-615081856146077638035111/145750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0290_15 : ReplayLeaf 147 8 := (decodeReplayLeaf 16 3664218049257377130550100244117721417648154264141208849189404640142517985770888066118858120941556355750682619690679089794165176308478025412921769652238238982423330776704970326139184177160329773672671055508835559988928147804381368561100845322834178 (-49209001803747350597709/11660000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0290_16 : ReplayLeaf 147 8 := (decodeReplayLeaf 16 3663971462958017641896113668872201362532975282726075446096268483738235362359118005568940864142687594056569111216971367224716558345329062166677770152274938750596892765771316929372443785008175413539611737669019436464645183121226308349881851398295814 (-307535561786589885005289/72875000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0290_17 : ReplayLeaf 147 8 := (decodeReplayLeaf 16 3661218146029728372406976267709497357987879225819579452433852345081746602088513076166860668057688635085354368109732875247552628423791897918343049224769972512491313036627247771113495918782392145545698772568843484749235368560036208602861396727927047 (-1229217884354533812810111/291500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0290 : ChartTree 147 8 :=
  .split 0 false
    (.split 1 true
      (.split 2 true
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band0Box0290_0)
            (.leaf leaf_relativeHlawka330Band0Box0290_1))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band0Box0290_2)
            (.leaf leaf_relativeHlawka330Band0Box0290_3)))
        (.leaf leaf_relativeHlawka330Band0Box0290_4))
      (.leaf leaf_relativeHlawka330Band0Box0290_5))
    (.split 1 true
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0290_6)
              (.leaf leaf_relativeHlawka330Band0Box0290_7))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0290_8)
              (.leaf leaf_relativeHlawka330Band0Box0290_9)))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0290_10)
              (.leaf leaf_relativeHlawka330Band0Box0290_11))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0290_12)
              (.leaf leaf_relativeHlawka330Band0Box0290_13))))
        (.leaf leaf_relativeHlawka330Band0Box0290_14))
      (.split 2 true
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band0Box0290_15)
          (.leaf leaf_relativeHlawka330Band0Box0290_16))
        (.leaf leaf_relativeHlawka330Band0Box0290_17)))

private def supportIndex_relativeHlawka330Band0Box0290 {n : ℕ} (start : ℕ) (h : start+n≤147)
    (j : Fin n) : Fin 147 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0290_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0290.support (supportIndex_relativeHlawka330Band0Box0290 0 (by decide) j)).witness).Valid supportGridRelative531d160n64 (531/371:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0290_through128 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0290.support (supportIndex_relativeHlawka330Band0Box0290 64 (by decide) j)).witness).Valid supportGridRelative531d160n64 (531/371:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0290_through147 : ∀ j : Fin 19, ((model_relativeHlawka330Band0Box0290.support (supportIndex_relativeHlawka330Band0Box0290 128 (by decide) j)).witness).Valid supportGridRelative531d160n64 (531/371:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0290 : ∀ j, ((model_relativeHlawka330Band0Box0290.support j).witness).Valid supportGridRelative531d160n64 (531/371:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0290 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0290_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0290 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0290_through128 a
    rwa [hEq] at hValid
  by_cases ht147 : j.val<147
  · let a : Fin 19 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0290 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0290_through147 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0290_0_valid : leaf_relativeHlawka330Band0Box0290_0.Valid model_relativeHlawka330Band0Box0290 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0290) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0290_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0290_1_valid : leaf_relativeHlawka330Band0Box0290_1.Valid model_relativeHlawka330Band0Box0290 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0290) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0290_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0290_2_valid : leaf_relativeHlawka330Band0Box0290_2.Valid model_relativeHlawka330Band0Box0290 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0290) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band0Box0290_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0290_3_valid : leaf_relativeHlawka330Band0Box0290_3.Valid model_relativeHlawka330Band0Box0290 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0290) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0290_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0290_4_valid : leaf_relativeHlawka330Band0Box0290_4.Valid model_relativeHlawka330Band0Box0290 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0290) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0290_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0290_5_valid : leaf_relativeHlawka330Band0Box0290_5.Valid model_relativeHlawka330Band0Box0290 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0290) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band0Box0290_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0290_6_valid : leaf_relativeHlawka330Band0Box0290_6.Valid model_relativeHlawka330Band0Box0290 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0290) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0290_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0290_7_valid : leaf_relativeHlawka330Band0Box0290_7.Valid model_relativeHlawka330Band0Box0290 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0290) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0290_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0290_8_valid : leaf_relativeHlawka330Band0Box0290_8.Valid model_relativeHlawka330Band0Box0290 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0290) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band0Box0290_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0290_9_valid : leaf_relativeHlawka330Band0Box0290_9.Valid model_relativeHlawka330Band0Box0290 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0290) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0290_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0290_10_valid : leaf_relativeHlawka330Band0Box0290_10.Valid model_relativeHlawka330Band0Box0290 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0290) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0290_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0290_11_valid : leaf_relativeHlawka330Band0Box0290_11.Valid model_relativeHlawka330Band0Box0290 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0290) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0290_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0290_12_valid : leaf_relativeHlawka330Band0Box0290_12.Valid model_relativeHlawka330Band0Box0290 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0290) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band0Box0290_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0290_13_valid : leaf_relativeHlawka330Band0Box0290_13.Valid model_relativeHlawka330Band0Box0290 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0290) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0290_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0290_14_valid : leaf_relativeHlawka330Band0Box0290_14.Valid model_relativeHlawka330Band0Box0290 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0290) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0290_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0290_15_valid : leaf_relativeHlawka330Band0Box0290_15.Valid model_relativeHlawka330Band0Box0290 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0290) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka330Band0Box0290_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0290_16_valid : leaf_relativeHlawka330Band0Box0290_16.Valid model_relativeHlawka330Band0Box0290 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0290) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band0Box0290_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0290_17_valid : leaf_relativeHlawka330Band0Box0290_17.Valid model_relativeHlawka330Band0Box0290 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0290) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band0Box0290_17 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0290 : tree_relativeHlawka330Band0Box0290.Valid model_relativeHlawka330Band0Box0290 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0290_0_valid,leaf_relativeHlawka330Band0Box0290_1_valid⟩,⟨leaf_relativeHlawka330Band0Box0290_2_valid,leaf_relativeHlawka330Band0Box0290_3_valid⟩⟩,leaf_relativeHlawka330Band0Box0290_4_valid⟩,leaf_relativeHlawka330Band0Box0290_5_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0290_6_valid,leaf_relativeHlawka330Band0Box0290_7_valid⟩,⟨leaf_relativeHlawka330Band0Box0290_8_valid,leaf_relativeHlawka330Band0Box0290_9_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band0Box0290_10_valid,leaf_relativeHlawka330Band0Box0290_11_valid⟩,⟨leaf_relativeHlawka330Band0Box0290_12_valid,leaf_relativeHlawka330Band0Box0290_13_valid⟩⟩⟩,leaf_relativeHlawka330Band0Box0290_14_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0290_15_valid,leaf_relativeHlawka330Band0Box0290_16_valid⟩,leaf_relativeHlawka330Band0Box0290_17_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0290 (p : ℝ) (hpa : (53/16 : ℝ)≤p) (hpb : p≤(531/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (70169279/58300000 : ℝ) (258358449/116600000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0290.orders model_relativeHlawka330Band0Box0290.signs := by
    simpa only [model_relativeHlawka330Band0Box0290,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0290.orders model_relativeHlawka330Band0Box0290.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0290.orders model_relativeHlawka330Band0Box0290.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0290.caps j).Valid (53/16 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0290_0_valid
    · exact cap_relativeHlawka330Band0Box0290_1_valid
    · exact cap_relativeHlawka330Band0Box0290_2_valid
    · exact cap_relativeHlawka330Band0Box0290_3_valid
    · exact cap_relativeHlawka330Band0Box0290_4_valid
    · exact cap_relativeHlawka330Band0Box0290_5_valid
    · exact cap_relativeHlawka330Band0Box0290_6_valid
    · exact cap_relativeHlawka330Band0Box0290_7_valid
  have hExtra : model_relativeHlawka330Band0Box0290.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0290.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0290,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0290.signs i (model_relativeHlawka330Band0Box0290.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0290 p (53/16 : ℝ) (531/160:ℚ) (531/371:ℚ) supportGridRelative531d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative531d160n64,support_relativeHlawka330Band0Box0290,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0290 valid_relativeHlawka330Band0Box0290
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (53/16 : ℝ)≤p) (hb : p≤(531/160 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (70169279/58300000 : ℝ) (258358449/116600000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0290 p ha hb X h he ht

#print axioms solution
